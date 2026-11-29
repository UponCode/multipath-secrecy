import Defer

set_option autoImplicit false

/-!
# Comparison with the value of an attempt that is still in flight

In `Defer.lean` the experiment tree receives no observation of an attempt before its delivery:
the attempt's randomness is chosen at sending, but until delivery it affects nothing. The real
sender waits for an answer from the moment of sending. A string brought to it before the
receiver has checked the attempt it compares with its confirmation string, and the outcome of
the comparison depends on the randomness of the attempt in flight. Here the experiment tree is
extended by a step `probe`: one comparison of the round output of an attempt in flight with a
test chosen by the tree.

## Stopping rule

If the test matches, the experiment ends with the verdict "yes" over all variants of the
remaining steps: the match is counted as an event as a whole, and what would happen next is not
played out. The experiment ends here in the same way as after an accepted own sending of the
adversary in `Retry.lean`; the difference is that there the verdict is given by the tree, and
here it is always "yes". If the test does not match, the experiment continues; the tree has then
learned exactly that there was no match.

## What is proved

* `flyQ_le`: for any hash key, mask stock and attempts in flight, the count of the real game
  `flyQ` is at most the count of the game without comparison steps (`mute`, the tree from
  `Defer.lean`) plus the count of matches `hitQ`.
* `hits_over`, `hit_bound`: if each test in the tree is passed by at most a fraction `1 / 2^c`
  of the round outputs (`Rare`), the count of matches from the start of the game, multiplied by
  `2^c`, is at most `q` full counts, where `q` bounds the number of comparison steps on a path.
  The hash function, hash key and mask stock are arbitrary.
* `probe_bound`: together with `Defer.defer_exact` and under the same condition `Rare`, the
  count of the real game is at most the count of the atomic game of the settled tree without
  comparisons plus `q / 2^c`, in fractions.
* `missQ`: a counter for a different question: whether a sending step found the mask in the
  stock and whether a delivery step found the attempt in flight. The theorem about it for the
  game is `Await.await_sent`.

## How the proof of the match estimate is built

A match depends on the randomness of the attempt chosen at sending. Therefore the estimate does
not hold for fixed attempts in flight and is proved in a sum over the randomness of all attempts
that are in flight at once: `over` is such a sum over a list of attempts. Before delivery no
step of the tree depends on the randomness of the attempt, so the sum over it can be moved out
to the comparison step (`over_pull`), and there the test is passed by at most
`roundSize / 2^c` variants (`rare_count`). In `hitQ` matches are counted with repeats (after a
match the count goes on); this only increases the right-hand side in `flyQ_le`.

## Assumptions and what is fixed by the types

* The test `test` is any function of the round output. The tree chooses it at the point of the
  step: it can depend on everything the tree has received earlier. Of the attempt in flight the
  tree has received nothing before this step (as in `Defer.lean`), so the test does not depend
  on it either.
* The condition `Rare c` refers to the test, not to the adversary: the test is passed by at most
  `2^g / 2^c` of the `2^g` round outputs. A comparison with a confirmation string of `c` bits is
  such a test (`Await.conf_rare`).
* A step `probe` under a number under which nothing is in flight does nothing.
* The number `q` in the type of the tree bounds the number of steps `probe` on each path. They do
  not consume randomness and do not enter the normalization of the count: all paths still have
  `roundSize^(e + r)` variants.
* After a test that did not match, the randomness of the attempt remains the same, and delivery
  goes with the same key. The count runs over all variants of the randomness, so what the tree
  learned from the non-match is accounted for exactly, not by an estimate.
* The tree can express several steps `probe` under one number; `hit_bound` counts each of them.

## What is not here

Observations of the attempt in flight (its packets and tag before delivery). Continuations of
the experiment after a match.
-/

namespace Retry
namespace Probe

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open Confirm.Loss (modifyAt)
open Retry.Defer

/-- An experiment with deferred delivery and comparisons: at most `e` early sendings, at most
`r` deliveries and adversary's own sendings, and at most `q` comparisons on each path. The steps
`leaf`, `emit`, `deliver`, `solo` are as in `Retry.Defer.DExp`. The step `probe i test` is one
comparison: if the attempt under mask number `i` is in flight, its round output is checked by
the function `test`; on a match the experiment ends with the verdict "yes", otherwise it goes on
along `next`. The continuation is told nothing: it runs only after a non-match or when no
attempt under this number is in flight. -/
inductive QExp (g w m : Nat) : Nat → Nat → Nat → Type where
  | leaf {e r q : Nat} (verdict : Bool) : QExp g w m e r q
  | emit {e r q : Nat} (i : Nat) (next : QExp g w m e r q) : QExp g w m (e+1) r q
  | deliver {e r q : Nat} (i : Nat) (attack : Attack (g + (w + w)) m w)
      (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
      (next : View (g + (w + w)) m w → BitVec g → BitVec g → QExp g w m e r q)
      (idle : QExp g w m e r q) : QExp g w m e (r+1) q
  | solo {e r q : Nat} (i : Nat) (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool)
      (next : QExp g w m e r q) : QExp g w m e (r+1) q
  | probe {e r q : Nat} (i : Nat) (test : BitVec g → Bool) (next : QExp g w m e r q) :
      QExp g w m e r (q+1)

/-- The same tree without comparison steps: the experiment from `Defer.lean` in which no
comparison matched and nothing stopped it. -/
def mute {g w m : Nat} : {e r q : Nat} → QExp g w m e r q → DExp g w m e r
  | _, _, _, .leaf b => .leaf b
  | _, _, _, .emit i next => .emit i (mute next)
  | _, _, _, .deliver i attack ack next idle =>
    .deliver i attack ack (fun v a b => mute (next v a b)) (mute idle)
  | _, _, _, .solo i key tg caught next => .solo i key tg caught (mute next)
  | _, _, _, .probe _ _ next => mute next

/-- Each test in the tree is rare: it is passed by at most `2^g / 2^c` of the `2^g` round
outputs. -/
def Rare {g w m : Nat} (c : Nat) : {e r q : Nat} → QExp g w m e r q → Prop
  | _, _, _, .leaf _ => True
  | _, _, _, .emit _ next => Rare c next
  | _, _, _, .deliver _ _ _ next idle => (∀ v a b, Rare c (next v a b)) ∧ Rare c idle
  | _, _, _, .solo _ _ _ _ next => Rare c next
  | _, _, _, .probe _ test next =>
    2^c * mass (words g) (fun u => if test u then 1 else 0) ≤ 2^g ∧ Rare c next

section Counters

variable {K : Type} {g w m : Nat}

/-- The real game with deferred delivery and comparisons. The number of variants of Alice's
private randomness in all attempts for which the experiment ends with the verdict "yes"; the
hash key, mask stock and attempts in flight are given. The steps `emit`, `deliver`, `solo` and
the leaf are counted as in `Retry.Defer.flyX`. The step `probe i test`: if the attempt under
number `i` is in flight and its round output passes the test `test`, the count is the number of
all variants of the remaining steps (the verdict "yes" under any continuation); otherwise the
count of the continuation. The step chooses no randomness. -/
def flyQ (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {e r q : Nat} → QExp g w m e r q → K → List (MCell w) → Flights g w m → Nat
  | e, r, _, .leaf b, _, _, _ => (if b then 1 else 0) * (roundSize (g + (w + w)) m)^(e + r)
  | _, _, _, .emit i next, k, pool, fl =>
    tryEmit (fun a rest key masks => flyQ hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
      (roundSize (g + (w + w)) m * flyQ hash next k pool fl)
      (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
  | _, _, _, .deliver i attack ack next idle, k, pool, fl =>
    flyStep (fun f => roundSize (g + (w + w)) m *
        afterR ack (fun v a b ps => flyQ hash (next v a b) k ps (upd fl i none))
          (modifyAt takeFly none i pool).2
          (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
      (tryRound (afterR ack (fun v a b ps => flyQ hash (next v a b) k ps fl))
        (fun rest => roundSize (g + (w + w)) m * flyQ hash idle k rest fl) hash attack k
        (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
      (fl i)
  | e, r+1, _, .solo i key tg caught next, k, pool, fl =>
    trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
      (fun rest => roundSize (g + (w + w)) m * flyQ hash next k rest fl) (hash k) key tg
      (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
  | e, r, _, .probe i test next, k, pool, fl =>
    flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
        else flyQ hash next k pool fl)
      (flyQ hash next k pool fl) (fl i)

/-- The count of matches. The experiment passes the comparisons without stopping at a match. The
verdicts of the leaves are not counted; after an accepted own sending of the adversary the count
does not continue. Each step `probe` at which the test matched adds the number of all variants
of the remaining steps. Matches on one path are added up, so this is a count with repeats. In the
estimates it enters through the inequality `flyQ_le`; that it is at least the number of variants
in which at least one comparison matched is an explanation, not stated as a separate lemma. -/
def hitQ (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {e r q : Nat} → QExp g w m e r q → K → List (MCell w) → Flights g w m → Nat
  | _, _, _, .leaf _, _, _, _ => 0
  | _, _, _, .emit i next, k, pool, fl =>
    tryEmit (fun a rest key masks => hitQ hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
      (roundSize (g + (w + w)) m * hitQ hash next k pool fl)
      (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
  | _, _, _, .deliver i attack ack next idle, k, pool, fl =>
    flyStep (fun f => roundSize (g + (w + w)) m *
        afterR ack (fun v a b ps => hitQ hash (next v a b) k ps (upd fl i none))
          (modifyAt takeFly none i pool).2
          (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
      (tryRound (afterR ack (fun v a b ps => hitQ hash (next v a b) k ps fl))
        (fun rest => roundSize (g + (w + w)) m * hitQ hash idle k rest fl) hash attack k
        (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
      (fl i)
  | _, _, _, .solo i key tg _ next, k, pool, fl =>
    trySolo 0 (fun rest => roundSize (g + (w + w)) m * hitQ hash next k rest fl) (hash k) key tg
      (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
  | e, r, _, .probe i test next, k, pool, fl =>
    flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r) else 0) 0
        (fl i) +
      hitQ hash next k pool fl

/-- The count of discrepancies between the stock and the course of the tree. The number of
variants in which a sending step did not find Alice's mask in the stock or a delivery step did
not find the attempt in flight; such a step counts all variants of the remaining steps. Leaves,
accepted the adversary's own sendings and comparisons are not counted: the count passes the
comparisons, as in the tree without stops. For an arbitrary tree both cases are permissible (a
sending step without a mask does nothing, a delivery without an attempt in flight is an atomic
attempt). For the tree of the game `Await.flyT`, where a sending step stands only after a ledger
check and a delivery step only for an attempt that is in flight according to the ledger, both
cases would mean that the ledger diverged from the stock of the game. -/
def missQ (hash : K → BitVec (g + (w + w)) → BitVec w) :
    {e r q : Nat} → QExp g w m e r q → K → List (MCell w) → Flights g w m → Nat
  | _, _, _, .leaf _, _, _, _ => 0
  | _, r, _, .emit (e := e) i next, k, pool, fl =>
    tryEmit (fun a rest key masks => missQ hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
      ((roundSize (g + (w + w)) m)^(e + 1 + r))
      (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
  | e, _, _, .deliver (r := r) i attack ack next _, k, pool, fl =>
    flyStep (fun f => roundSize (g + (w + w)) m *
        afterR ack (fun v a b ps => missQ hash (next v a b) k ps (upd fl i none))
          (modifyAt takeFly none i pool).2
          (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
          (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
      ((roundSize (g + (w + w)) m)^(e + (r + 1))) (fl i)
  | _, _, _, .solo i key tg _ next, k, pool, fl =>
    trySolo 0 (fun rest => roundSize (g + (w + w)) m * missQ hash next k rest fl) (hash k) key tg
      (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
  | _, _, _, .probe _ _ next, k, pool, fl => missQ hash next k pool fl

end Counters

/-! ## Sums and steps -/

section Sums

variable {L m : Nat}

/-- The sum over the randomness of one attempt is monotone. -/
theorem fsum_mono {F G : BitVec L → Tape (BitVec L) m → Nat}
    (h : ∀ key masks, F key masks ≤ G key masks) : fsum L m F ≤ fsum L m G :=
  mass_mono _ (fun key => mass_mono _ (fun masks => h key masks))

/-- A sum of a sum is a sum of sums. -/
theorem fsum_add (F G : BitVec L → Tape (BitVec L) m → Nat) :
    fsum L m (fun key masks => F key masks + G key masks) = fsum L m F + fsum L m G := by
  unfold fsum
  rw [mass_congr _ (fun key => mass_add _ (fun masks => F key masks) (fun masks => G key masks)),
    mass_add]

end Sums

section Split

variable {K : Type} {g w m : Nat}

/-- The count of an atomic attempt is at most the sum of two counts, if this holds for the
continuations. -/
theorem tryRound_split
    (A B C : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (sA sB sC : List (MCell w) → Nat)
    (hA : ∀ ps v y z, A ps v y z ≤ B ps v y z + C ps v y z)
    (hs : ∀ ps, sA ps ≤ sB ps + sC ps)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (cell : MCell w) (rest : List (MCell w)) :
    tryRound A sA hash attack k cell rest ≤
      tryRound B sB hash attack k cell rest + tryRound C sC hash attack k cell rest := by
  cases cell with
  | mk oa ob =>
    cases oa with
    | none => exact hs rest
    | some a =>
      show mass _ (fun key => mass _ (fun masks => A rest _ key _)) ≤
        mass _ (fun key => mass _ (fun masks => B rest _ key _)) +
          mass _ (fun key => mass _ (fun masks => C rest _ key _))
      rw [← mass_add]
      apply mass_mono
      intro key
      rw [← mass_add]
      apply mass_mono
      intro masks
      exact hA _ _ _ _

/-- The count of an adversary's own sending is at most the sum of two counts, if this holds for the
parts. -/
theorem trySolo_split (aA aB aC : Nat) (cA cB cC : List (MCell w) → Nat)
    (ha : aA ≤ aB + aC) (hc : ∀ ps, cA ps ≤ cB ps + cC ps)
    (h : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) :
    trySolo aA cA h key tg ob rest ≤
      trySolo aB cB h key tg ob rest + trySolo aC cC h key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some b =>
    by_cases ok : tag h b key = tg
    · show (if tag h b key = tg then _ else _) ≤
        (if tag h b key = tg then _ else _) + (if tag h b key = tg then _ else _)
      rw [ite_eq_left ok, ite_eq_left ok, ite_eq_left ok]
      exact ha
    · show (if tag h b key = tg then _ else _) ≤
        (if tag h b key = tg then _ else _) + (if tag h b key = tg then _ else _)
      rw [ite_eq_right ok, ite_eq_right ok, ite_eq_right ok]
      exact hc rest

/-- The count of the real game is at most the count of the game without stops at a match plus the
count of matches. It holds for any hash key, mask stock and attempts in flight. -/
theorem flyQ_le (hash : K → BitVec (g + (w + w)) → BitVec w) :
    ∀ {e r q : Nat} (T : QExp g w m e r q) (k : K) (pool : List (MCell w))
      (fl : Flights g w m),
      flyQ hash T k pool fl ≤ flyX hash (mute T) k pool fl + hitQ hash T k pool fl
  | _, _, _, .leaf b, _, _, _ => Nat.le_add_right _ _
  | _, _, _, .emit i next, k, pool, fl => by
    show tryEmit
        (fun a rest key masks => flyQ hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
        (roundSize (g + (w + w)) m * flyQ hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 ≤
      tryEmit
        (fun a rest key masks => flyX hash (mute next) k rest (upd fl i (some ⟨a, key, masks⟩)))
        (roundSize (g + (w + w)) m * flyX hash (mute next) k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2 +
      tryEmit
        (fun a rest key masks => hitQ hash next k rest (upd fl i (some ⟨a, key, masks⟩)))
        (roundSize (g + (w + w)) m * hitQ hash next k pool fl)
        (modifyAt takeA none i pool).1 (modifyAt takeA none i pool).2
    cases (modifyAt takeA none i pool).1 with
    | none =>
      show roundSize (g + (w + w)) m * flyQ hash next k pool fl ≤
        roundSize (g + (w + w)) m * flyX hash (mute next) k pool fl +
          roundSize (g + (w + w)) m * hitQ hash next k pool fl
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (flyQ_le hash next k pool fl)
    | some a =>
      show fsum (g + (w + w)) m (fun key masks => flyQ hash next k _ _) ≤
        fsum (g + (w + w)) m (fun key masks => flyX hash (mute next) k _ _) +
          fsum (g + (w + w)) m (fun key masks => hitQ hash next k _ _)
      rw [← fsum_add]
      exact fsum_mono (fun key masks => flyQ_le hash next k _ _)
  | _, _, _, .deliver i attack ack next idle, k, pool, fl => by
    show flyStep (fun f => roundSize (g + (w + w)) m *
          afterR ack (fun v a b ps => flyQ hash (next v a b) k ps (upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyQ hash (next v a b) k ps fl))
          (fun rest => roundSize (g + (w + w)) m * flyQ hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i) ≤
      flyStep (fun f => roundSize (g + (w + w)) m *
          afterR ack (fun v a b ps => flyX hash (mute (next v a b)) k ps (upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => flyX hash (mute (next v a b)) k ps fl))
          (fun rest => roundSize (g + (w + w)) m * flyX hash (mute idle) k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i) +
      flyStep (fun f => roundSize (g + (w + w)) m *
          afterR ack (fun v a b ps => hitQ hash (next v a b) k ps (upd fl i none))
            (modifyAt takeFly none i pool).2
            (tryView hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks) f.key
            (theirKey hash attack k f.pad (modifyAt takeFly none i pool).1 f.key f.masks))
        (tryRound (afterR ack (fun v a b ps => hitQ hash (next v a b) k ps fl))
          (fun rest => roundSize (g + (w + w)) m * hitQ hash idle k rest fl) hash attack k
          (modifyAt takeRound (none, none) i pool).1 (modifyAt takeRound (none, none) i pool).2)
        (fl i)
    cases fl i with
    | some f =>
      show roundSize (g + (w + w)) m * _ ≤
        roundSize (g + (w + w)) m * _ + roundSize (g + (w + w)) m * _
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (flyQ_le hash (next _ _ _) k _ _)
    | none =>
      exact tryRound_split
        (afterR ack (fun v a b ps => flyQ hash (next v a b) k ps fl))
        (afterR ack (fun v a b ps => flyX hash (mute (next v a b)) k ps fl))
        (afterR ack (fun v a b ps => hitQ hash (next v a b) k ps fl))
        (fun rest => roundSize (g + (w + w)) m * flyQ hash idle k rest fl)
        (fun rest => roundSize (g + (w + w)) m * flyX hash (mute idle) k rest fl)
        (fun rest => roundSize (g + (w + w)) m * hitQ hash idle k rest fl)
        (fun ps v y z => flyQ_le hash (next v (outOf y) (outOf z)) k _ fl)
        (fun ps => by
          show roundSize (g + (w + w)) m * _ ≤
            roundSize (g + (w + w)) m * _ + roundSize (g + (w + w)) m * _
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (flyQ_le hash idle k ps fl)) hash attack k _ _
  | e, r+1, _, .solo i key tg caught next, k, pool, fl => by
    show trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize (g + (w + w)) m * flyQ hash next k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 ≤
      trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
        (fun rest => roundSize (g + (w + w)) m * flyX hash (mute next) k rest fl) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 +
      trySolo 0 (fun rest => roundSize (g + (w + w)) m * hitQ hash next k rest fl) (hash k)
        key tg (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2
    exact trySolo_split
      ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1)))
      ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(e + (r+1))) 0
      (fun rest => roundSize (g + (w + w)) m * flyQ hash next k rest fl)
      (fun rest => roundSize (g + (w + w)) m * flyX hash (mute next) k rest fl)
      (fun rest => roundSize (g + (w + w)) m * hitQ hash next k rest fl)
      (Nat.le_add_right _ _)
      (fun ps => by
        show roundSize (g + (w + w)) m * _ ≤
          roundSize (g + (w + w)) m * _ + roundSize (g + (w + w)) m * _
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (flyQ_le hash next k ps fl)) (hash k) key tg _ _
  | e, r, _, .probe i test next, k, pool, fl => by
    have ih := flyQ_le hash next k pool fl
    show flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
          else flyQ hash next k pool fl) (flyQ hash next k pool fl) (fl i) ≤
      flyX hash (mute next) k pool fl +
        (flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
          else 0) 0 (fl i) + hitQ hash next k pool fl)
    cases fl i with
    | none =>
      show flyQ hash next k pool fl ≤
        flyX hash (mute next) k pool fl + (0 + hitQ hash next k pool fl)
      rw [Nat.zero_add]
      exact ih
    | some f =>
      show (if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
          else flyQ hash next k pool fl) ≤
        flyX hash (mute next) k pool fl +
          ((if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r) else 0) +
            hitQ hash next k pool fl)
      cases test (outOf f.key) with
      | true =>
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      | false =>
        show flyQ hash next k pool fl ≤
          flyX hash (mute next) k pool fl + (0 + hitQ hash next k pool fl)
        rw [Nat.zero_add]
        exact ih

end Split

/-! ## The sum over the randomness of all attempts in flight -/

section Over

variable {g w m : Nat}

/-- The mask numbers of the attempts in the list. -/
def names (L : List (Nat × BitVec w)) : List Nat := L.map fun p => p.1

/-- The sum of the value `F` over the randomness of all attempts of the list `L`: for each pair
(mask number, Alice's mask) all round keys and split masks are enumerated, and the attempt with
this randomness is put into the table of attempts in flight. The attempt at the head of the list
is put last. -/
def over : List (Nat × BitVec w) → (Flights g w m → Nat) → Flights g w m → Nat
  | [], F, fl => F fl
  | p :: L, F, fl =>
    over L (fun fl' => fsum (g + (w + w)) m (fun key masks =>
      F (upd fl' p.1 (some ⟨p.2, key, masks⟩)))) fl

/-- A number is in the list with a new attempt if it is its number or was already in the list. -/
theorem mem_names_cons (x : Nat) (p : Nat × BitVec w) (l : List (Nat × BitVec w)) :
    x ∈ names (p :: l) ↔ x = p.1 ∨ x ∈ names l := by
  unfold names
  rw [List.map_cons, List.mem_cons]

/-- The numbers of a concatenated list are the numbers of both its parts. -/
theorem mem_names_app (x : Nat) (a b : List (Nat × BitVec w)) :
    x ∈ names (a ++ b) ↔ x ∈ names a ∨ x ∈ names b := by
  unfold names
  rw [List.map_append, List.mem_append]

/-- The sum over attempts in flight does not change when a summand is replaced by an equal one. -/
theorem over_congr {F G : Flights g w m → Nat} (h : ∀ fl, F fl = G fl)
    (L : List (Nat × BitVec w)) (fl : Flights g w m) : over L F fl = over L G fl := by
  rw [show F = G from funext h]

/-- The sum over attempts in flight is monotone. -/
theorem over_mono : ∀ (L : List (Nat × BitVec w)) (F G : Flights g w m → Nat),
    (∀ fl, F fl ≤ G fl) → ∀ fl, over L F fl ≤ over L G fl
  | [], _, _, h, fl => h fl
  | _ :: L, _, _, h, fl => over_mono L _ _ (fun _ => fsum_mono (fun _ _ => h _)) fl

/-- A sum of a sum is a sum of sums. -/
theorem over_add : ∀ (L : List (Nat × BitVec w)) (F G : Flights g w m → Nat)
    (fl : Flights g w m), over L (fun x => F x + G x) fl = over L F fl + over L G fl
  | [], _, _, _ => rfl
  | p :: L, F, G, fl =>
    (over_congr (fun fl' => fsum_add
      (fun key masks => F (upd fl' p.1 (some ⟨p.2, key, masks⟩)))
      (fun key masks => G (upd fl' p.1 (some ⟨p.2, key, masks⟩)))) L fl).trans
      (over_add L _ _ fl)

/-- A constant factor is taken out of the sum over attempts in flight. -/
theorem over_scale (c : Nat) : ∀ (L : List (Nat × BitVec w)) (F : Flights g w m → Nat)
    (fl : Flights g w m), over L (fun x => c * F x) fl = c * over L F fl
  | [], _, _ => rfl
  | p :: L, F, fl =>
    (over_congr (fun fl' => fsum_scale c
      (fun key masks => F (upd fl' p.1 (some ⟨p.2, key, masks⟩)))) L fl).trans
      (over_scale c L _ fl)

/-- The sum of a constant over the attempts of the list: each attempt accounts for `roundSize`
variants. -/
theorem over_const (c : Nat) : ∀ (L : List (Nat × BitVec w)) (fl : Flights g w m),
    over L (fun _ => c) fl = (roundSize (g + (w + w)) m)^L.length * c
  | [], _ => by
    show c = (roundSize (g + (w + w)) m)^0 * c
    rw [Nat.pow_zero, Nat.one_mul]
  | p :: L, fl => by
    show over L (fun fl' => fsum (g + (w + w)) m (fun _ _ => c)) fl =
      (roundSize (g + (w + w)) m)^(L.length + 1) * c
    rw [over_congr (fun _ => fsum_const c) L fl, over_const _ L fl, Nat.pow_succ, Nat.mul_assoc]

/-- The sum over the randomness of the attempts of the list commutes with the sum over the
randomness of one more attempt. -/
theorem over_fsum : ∀ (L : List (Nat × BitVec w))
    (G : BitVec (g + (w + w)) → Tape (BitVec (g + (w + w))) m → Flights g w m → Nat)
    (fl : Flights g w m),
    over L (fun fl' => fsum (g + (w + w)) m (fun key masks => G key masks fl')) fl =
      fsum (g + (w + w)) m (fun key masks => over L (G key masks) fl)
  | [], _, _ => rfl
  | p :: L, G, fl => by
    show over L (fun fl' => fsum (g + (w + w)) m (fun k1 m1 =>
        fsum (g + (w + w)) m (fun key masks =>
          G key masks (upd fl' p.1 (some ⟨p.2, k1, m1⟩))))) fl =
      fsum (g + (w + w)) m (fun key masks => over L (fun fl' =>
        fsum (g + (w + w)) m (fun k1 m1 => G key masks (upd fl' p.1 (some ⟨p.2, k1, m1⟩)))) fl)
    rw [over_congr (fun fl' => fsum_swap (fun k1 m1 key masks =>
      G key masks (upd fl' p.1 (some ⟨p.2, k1, m1⟩)))) L fl]
    exact over_fsum L (fun key masks fl' => fsum (g + (w + w)) m (fun k1 m1 =>
      G key masks (upd fl' p.1 (some ⟨p.2, k1, m1⟩)))) fl

/-- If there is no attempt under number `j` in the list, then under the sum sign the table value
under this number is the same as at the start. -/
theorem over_at (j : Nat) : ∀ (L : List (Nat × BitVec w)) (F G : Flights g w m → Nat)
    (fl : Flights g w m), j ∉ names L → (∀ fl', fl' j = fl j → F fl' = G fl') →
    over L F fl = over L G fl
  | [], _, _, fl, _, h => h fl rfl
  | p :: L, F, G, fl, nin, h => by
    have ne : j ≠ p.1 := fun e => nin ((mem_names_cons j p L).mpr (Or.inl e))
    have nin' : j ∉ names L := fun hm => nin ((mem_names_cons j p L).mpr (Or.inr hm))
    exact over_at j L _ _ fl nin' (fun fl' e => fsum_congr (fun key masks =>
      h _ ((upd_other fl' p.1 j _ ne).trans e)))

/-- The sum over the randomness of an attempt from the middle of the list can be made the inner
one if before it in the list there is no attempt under the same number. -/
theorem over_pull (j : Nat) (b : BitVec w) (post : List (Nat × BitVec w)) :
    ∀ (pre : List (Nat × BitVec w)) (F : Flights g w m → Nat) (fl : Flights g w m),
      j ∉ names pre →
      over (pre ++ (j, b) :: post) F fl =
        over (pre ++ post) (fun fl' => fsum (g + (w + w)) m (fun key masks =>
          F (upd fl' j (some ⟨b, key, masks⟩)))) fl
  | [], _, _, _ => rfl
  | p :: pre, F, fl, nin => by
    have ne : j ≠ p.1 := fun e => nin ((mem_names_cons j p pre).mpr (Or.inl e))
    have nin' : j ∉ names pre := fun hm => nin ((mem_names_cons j p pre).mpr (Or.inr hm))
    show over (pre ++ (j, b) :: post) (fun fl' => fsum (g + (w + w)) m (fun k1 m1 =>
        F (upd fl' p.1 (some ⟨p.2, k1, m1⟩)))) fl =
      over (pre ++ post) (fun fl' => fsum (g + (w + w)) m (fun k1 m1 =>
        fsum (g + (w + w)) m (fun key masks =>
          F (upd (upd fl' p.1 (some ⟨p.2, k1, m1⟩)) j (some ⟨b, key, masks⟩))))) fl
    rw [over_pull j b post pre _ fl nin']
    apply over_congr
    intro fl'
    rw [fsum_swap]
    apply fsum_congr
    intro k1 m1
    apply fsum_congr
    intro key masks
    rw [upd_comm fl' j p.1 _ _ ne]

/-- An attempt under a number from the list can be singled out: before the first such attempt in
the list there is no attempt under the same number. -/
theorem mem_split : ∀ (L : List (Nat × BitVec w)) (j : Nat), j ∈ names L →
    ∃ pre b post, L = pre ++ (j, b) :: post ∧ j ∉ names pre
  | [], _, h => nomatch h
  | p :: L, j, h => by
    by_cases e : p.1 = j
    · refine ⟨[], p.2, L, ?_, fun hm => nomatch hm⟩
      rw [← e]
      rfl
    · have hm : j ∈ names L := by
        cases (mem_names_cons j p L).mp h with
        | inl e' => exact absurd e'.symm e
        | inr hm => exact hm
      obtain ⟨pre, b, post, eL, nin⟩ := mem_split L j hm
      refine ⟨p :: pre, b, post, by rw [eL]; rfl, ?_⟩
      intro hp
      cases (mem_names_cons j p pre).mp hp with
      | inl e' => exact e e'.symm
      | inr hq => exact nin hq

/-- The numbers of the attempts in the list are distinct. -/
def Apart : List (Nat × BitVec w) → Prop
  | [] => True
  | p :: L => p.1 ∉ names L ∧ Apart L

/-- If the numbers are distinct, then without one attempt they are also distinct, and its number
is not among the others. -/
theorem apart_split (j : Nat) (b : BitVec w) (post : List (Nat × BitVec w)) :
    ∀ pre : List (Nat × BitVec w), Apart (pre ++ (j, b) :: post) →
      j ∉ names (pre ++ post) ∧ Apart (pre ++ post)
  | [], h => h
  | p :: pre, h => by
    have h1 : p.1 ∉ names (pre ++ (j, b) :: post) := h.1
    obtain ⟨nin, ap⟩ := apart_split j b post pre h.2
    have ne : j ≠ p.1 := by
      intro e
      apply h1
      rw [mem_names_app, mem_names_cons]
      exact Or.inr (Or.inl e.symm)
    refine ⟨?_, ?_, ap⟩
    · intro hm
      cases (mem_names_cons j p (pre ++ post)).mp hm with
      | inl e => exact ne e
      | inr hq => exact nin hq
    · intro hm
      apply h1
      rw [mem_names_app, mem_names_cons]
      cases (mem_names_app p.1 pre post).mp hm with
      | inl hq => exact Or.inl hq
      | inr hq => exact Or.inr (Or.inr hq)

end Over

/-! ## The mask stock under the attempts in flight -/

section Holes

variable {w : Nat}

/-- In the stock under number `i` there is a cell, and Alice's mask is not in it. -/
def Hole (pool : List (MCell w)) (i : Nat) : Prop := ∃ a Q, Lifted a i pool Q

/-- Under each number of the list Alice's mask is not in the stock. -/
def Holes (pool : List (MCell w)) (L : List (Nat × BitVec w)) : Prop :=
  ∀ i, i ∈ names L → Hole pool i

/-- A step under another number leaves the cell without Alice's mask. -/
theorem hole_other {β : Type} (f : MCell w → β × MCell w) (d : β) (i j : Nat)
    (P : List (MCell w)) (h : Hole P i) (ne : j ≠ i) : Hole (modifyAt f d j P).2 i := by
  obtain ⟨a, Q, lf⟩ := h
  exact ⟨a, _, (lifted_other f d a i j P Q lf ne).2⟩

/-- Appending cells to the end of the stock leaves the cell without Alice's mask. -/
theorem hole_app (i : Nat) (P t : List (MCell w)) (h : Hole P i) : Hole (P ++ t) i := by
  obtain ⟨a, Q, lf⟩ := h
  exact ⟨a, _, lifted_app a i P Q t lf⟩

/-- An adversary's own sending leaves the cell without Alice's mask. -/
theorem hole_solo (i j : Nat) (P : List (MCell w)) (h : Hole P i) :
    Hole (modifyAt takeSolo none j P).2 i := by
  by_cases e : j = i
  · obtain ⟨a, Q, lf⟩ := h
    rw [e]
    exact ⟨a, _, (lifted_solo a i P Q lf).2⟩
  · exact hole_other takeSolo none i j P h e

/-- Under a number where Alice's mask is absent, a sending takes nothing and does not change the
stock. -/
theorem hole_take (i : Nat) (P : List (MCell w)) (h : Hole P i) :
    modifyAt takeA none i P = (none, P) := by
  obtain ⟨a, Q, lf⟩ := h
  exact (lifted_takeA a i P Q lf).1

/-- After a sending under number `i`, Alice's mask under this number is absent. -/
theorem hole_new (i : Nat) (a : BitVec w) (Q : List (MCell w))
    (h : (modifyAt takeA none i Q).1 = some a) : Hole (modifyAt takeA none i Q).2 i :=
  ⟨a, Q, lifted_of_take a i Q h⟩

end Holes

/-! ## How many variants a match gives -/

section Density

variable {g w m : Nat}

/-- If the test `test` is passed by at most `2^g / 2^c` round outputs, then it is passed by at
most `roundSize / 2^c` variants of the randomness of one attempt: the round output is a part of
the uniform key. -/
theorem rare_count (c : Nat) (test : BitVec g → Bool) (X : Nat)
    (rare : 2^c * mass (words g) (fun u => if test u then 1 else 0) ≤ 2^g) :
    2^c * fsum (g + (w + w)) m (fun key _ => if test (outOf key) then X else 0) ≤
      roundSize (g + (w + w)) m * X := by
  have len : (tapes (words (g + (w + w))) m).length = (2^(g + (w + w)))^m := by
    rw [WC.tapes_length, WC.words_length]
  have pt : ∀ (o : BitVec g) (p : BitVec (w + w)),
      (tapes (words (g + (w + w))) m).length *
          (if test (outOf (KeyGrowth.joinKey o p)) then X else 0) =
        (2^(g + (w + w)))^m * X * (if test o then 1 else 0) := by
    intro o p
    rw [KeyGrowth.outOf_joinKey, len]
    cases test o with
    | true =>
      show _ * X = _ * X * 1
      rw [Nat.mul_one]
    | false => rfl
  have e1 : fsum (g + (w + w)) m (fun key _ => if test (outOf key) then X else 0) =
      2^(w + w) * ((2^(g + (w + w)))^m * X) *
        mass (words g) (fun u => if test u then 1 else 0) := by
    unfold fsum
    rw [mass_congr _ (fun key => mass_const (tapes (words (g + (w + w))) m)
      (if test (outOf key) then X else 0)), KeyGrowth.mass_split,
      mass_congr _ (fun o => (mass_congr _ (fun p => pt o p)).trans (mass_const _ _)),
      WC.words_length,
      mass_congr _ (fun o => (Nat.mul_assoc (2^(w + w)) ((2^(g + (w + w)))^m * X)
        (if test o then 1 else 0)).symm),
      mass_scale_left]
  rw [e1]
  have a : 2^c * (2^(w + w) * ((2^(g + (w + w)))^m * X) *
      mass (words g) (fun u => if test u then 1 else 0)) =
      2^(w + w) * ((2^(g + (w + w)))^m * X) *
        (2^c * mass (words g) (fun u => if test u then 1 else 0)) := by
    ac_rfl
  have b : 2^(w + w) * ((2^(g + (w + w)))^m * X) * 2^g = roundSize (g + (w + w)) m * X := by
    show _ = 2^(g + (w + w)) * (2^(g + (w + w)))^m * X
    rw [Nat.pow_add 2 g (w + w)]
    ac_rfl
  rw [a, ← b]
  exact Nat.mul_le_mul_left _ rare

end Density

/-! ## The estimate of the number of matches -/

section Hits

variable {K : Type} {g w m : Nat}

/-- The number of variants when there is one more sending. -/
theorem pow_emit (R e r : Nat) : R^(e + 1 + r) = R * R^(e + r) := by
  rw [Nat.add_right_comm e 1 r, Nat.pow_succ, Nat.mul_comm]

/-- The number of variants when there is one more delivery. -/
theorem pow_land (R e r : Nat) : R^(e + (r + 1)) = R * R^(e + r) := by
  rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]

/-- The estimate carries over a step that multiplies the count by the number of variants of one
attempt. -/
theorem scale_bound (A R O q N X : Nat) (h : A * O ≤ q * (N * X)) :
    A * (R * O) ≤ q * (N * (R * X)) := by
  have e1 : A * (R * O) = R * (A * O) := by ac_rfl
  have e2 : q * (N * (R * X)) = R * (q * (N * X)) := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_le_mul_left R h

/-- The number of matches with the attempts of the list `L` in flight, in a sum over their
randomness. Suppose each test in the tree is rare (`Rare`), the numbers of the attempts in the
list are distinct, and under them there are no Alice's masks in the stock. Then the sum, over the
randomness of the attempts of the list, of the match count, multiplied by `2^c`, is at most `q`
full counts, where `q` bounds the number of comparisons on a path. The hash key and mask stock
are arbitrary. -/
theorem hits_over (hash : K → BitVec (g + (w + w)) → BitVec w) (c : Nat) :
    ∀ {e r q : Nat} (T : QExp g w m e r q) (k : K) (pool : List (MCell w))
      (L : List (Nat × BitVec w)), Rare c T → Apart L → Holes pool L →
      2^c * over L (fun fl => hitQ hash T k pool fl) (noFlights g w m) ≤
        q * ((roundSize (g + (w + w)) m)^L.length * (roundSize (g + (w + w)) m)^(e + r))
  | _, _, _, .leaf _, _, _, L, _, _, _ => by
    show 2^c * over L (fun _ => 0) (noFlights g w m) ≤ _
    rw [over_const, Nat.mul_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | _, r, q, .emit (e := e) i next, k, pool, L, rare, ap, holes => by
    cases ha : (modifyAt takeA none i pool).1 with
    | none =>
      have eq : ∀ fl : Flights g w m, hitQ hash (.emit i next) k pool fl =
          roundSize (g + (w + w)) m * hitQ hash next k pool fl := by
        intro fl
        show tryEmit _ _ (modifyAt takeA none i pool).1 _ = _
        rw [ha]
        rfl
      rw [over_congr eq, over_scale, pow_emit]
      exact scale_bound _ _ _ _ _ _ (hits_over hash c next k pool L rare ap holes)
    | some a =>
      have eq : ∀ fl : Flights g w m, hitQ hash (.emit i next) k pool fl =
          fsum (g + (w + w)) m (fun key masks =>
            hitQ hash next k (modifyAt takeA none i pool).2
              (upd fl i (some ⟨a, key, masks⟩))) := by
        intro fl
        show tryEmit _ _ (modifyAt takeA none i pool).1 _ = _
        rw [ha]
        rfl
      have nin : i ∉ names L := by
        intro hm
        have t := hole_take i pool (holes i hm)
        have ha' : (none : Option (BitVec w)) = some a := by
          rw [t] at ha
          exact ha
        exact nomatch ha'
      have holes' : Holes (modifyAt takeA none i pool).2 ((i, a) :: L) := by
        intro j hj
        cases (mem_names_cons j (i, a) L).mp hj with
        | inl e' =>
          rw [e']
          exact hole_new i a pool ha
        | inr hm =>
          exact hole_other takeA none j i pool (holes j hm) (fun e' => nin (by rw [e']; exact hm))
      have ih := hits_over hash c next k (modifyAt takeA none i pool).2 ((i, a) :: L) rare
        ⟨nin, ap⟩ holes'
      have ar : (roundSize (g + (w + w)) m)^(L.length + 1) *
          (roundSize (g + (w + w)) m)^(e + r) =
          (roundSize (g + (w + w)) m)^L.length * (roundSize (g + (w + w)) m)^(e + 1 + r) := by
        rw [Nat.pow_succ, pow_emit]
        ac_rfl
      rw [over_congr eq, ← ar]
      exact ih
  | e, _, q, .deliver (r := r) j attack ack next idle, k, pool, L, rare, ap, holes => by
    by_cases hm : j ∈ names L
    · obtain ⟨pre, b, post, eL, nin⟩ := mem_split L j hm
      subst eL
      obtain ⟨nin2, ap2⟩ := apart_split j b post pre ap
      have inner : ∀ fl' : Flights g w m, fl' j = noFlights g w m j →
          fsum (g + (w + w)) m (fun key masks =>
            hitQ hash (.deliver j attack ack next idle) k pool
              (upd fl' j (some ⟨b, key, masks⟩))) =
          fsum (g + (w + w)) m (fun key masks => roundSize (g + (w + w)) m *
            afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl')
              (modifyAt takeFly none j pool).2
              (tryView hash attack k b (modifyAt takeFly none j pool).1 key masks) key
              (theirKey hash attack k b (modifyAt takeFly none j pool).1 key masks)) := by
        intro fl' e'
        apply fsum_congr
        intro key masks
        show flyStep _ _ (upd fl' j (some ⟨b, key, masks⟩) j) = _
        rw [upd_same]
        show roundSize (g + (w + w)) m *
            afterR ack (fun v x y ps => hitQ hash (next v x y) k ps
              (upd (upd fl' j (some ⟨b, key, masks⟩)) j none)) _ _ _ _ = _
        rw [upd_idem, upd_none fl' j e']
      have holes2 : ∀ t : List (MCell w),
          Holes ((modifyAt takeFly none j pool).2 ++ t) (pre ++ post) := by
        intro t i hi
        have hi' : i ∈ names (pre ++ (j, b) :: post) := by
          rw [mem_names_app, mem_names_cons]
          cases (mem_names_app i pre post).mp hi with
          | inl h1 => exact Or.inl h1
          | inr h1 => exact Or.inr (Or.inr h1)
        exact hole_app i _ t (hole_other takeFly none i j pool (holes i hi')
          (fun e' => nin2 (by rw [e']; exact hi)))
      have each : ∀ (key : BitVec (g + (w + w))) (masks : Tape (BitVec (g + (w + w))) m),
          2^c * over (pre ++ post) (fun fl' => roundSize (g + (w + w)) m *
            afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl')
              (modifyAt takeFly none j pool).2
              (tryView hash attack k b (modifyAt takeFly none j pool).1 key masks) key
              (theirKey hash attack k b (modifyAt takeFly none j pool).1 key masks))
            (noFlights g w m) ≤
          q * ((roundSize (g + (w + w)) m)^(pre ++ post).length *
            (roundSize (g + (w + w)) m * (roundSize (g + (w + w)) m)^(e + r))) := by
        intro key masks
        rw [over_scale]
        exact scale_bound _ _ _ _ _ _
          (hits_over hash c (next _ _ _) k _ (pre ++ post) (rare.1 _ _ _) ap2 (holes2 _))
      have sw := over_fsum (pre ++ post) (fun key masks fl' => roundSize (g + (w + w)) m *
        afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl')
          (modifyAt takeFly none j pool).2
          (tryView hash attack k b (modifyAt takeFly none j pool).1 key masks) key
          (theirKey hash attack k b (modifyAt takeFly none j pool).1 key masks))
        (noFlights g w m)
      rw [over_pull j b post pre _ _ nin, over_at j (pre ++ post) _ _ _ nin2 inner, sw,
        ← fsum_scale]
      refine Nat.le_trans (fsum_mono each) ?_
      rw [fsum_const]
      have len : (pre ++ (j, b) :: post).length = (pre ++ post).length + 1 := by
        rw [List.length_append, List.length_append, List.length_cons]
        rfl
      rw [len, Nat.pow_succ, pow_land]
      apply Nat.le_of_eq
      ac_rfl
    · have inner : ∀ fl' : Flights g w m, fl' j = noFlights g w m j →
          hitQ hash (.deliver j attack ack next idle) k pool fl' =
          tryRound (afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl'))
            (fun rest => roundSize (g + (w + w)) m * hitQ hash idle k rest fl') hash attack k
            (modifyAt takeRound (none, none) j pool).1
            (modifyAt takeRound (none, none) j pool).2 := by
        intro fl' e'
        show flyStep _ _ (fl' j) = _
        rw [e']
        rfl
      have holes2 : ∀ t : List (MCell w),
          Holes ((modifyAt takeRound (none, none) j pool).2 ++ t) L := by
        intro t i hi
        exact hole_app i _ t (hole_other takeRound (none, none) i j pool (holes i hi)
          (fun e' => hm (by rw [e']; exact hi)))
      rw [over_at j L _ _ _ hm inner, pow_land]
      cases (modifyAt takeRound (none, none) j pool).1 with
      | mk oa ob =>
        cases oa with
        | none =>
          show 2^c * over L (fun fl' => roundSize (g + (w + w)) m *
            hitQ hash idle k (modifyAt takeRound (none, none) j pool).2 fl') (noFlights g w m) ≤ _
          rw [over_scale]
          have hz := holes2 []
          rw [List.append_nil] at hz
          exact scale_bound _ _ _ _ _ _ (hits_over hash c idle k _ L rare.2 ap hz)
        | some a =>
          have sw := over_fsum L (fun key masks fl' =>
            afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl')
              (modifyAt takeRound (none, none) j pool).2
              (tryView hash attack k a ob key masks) key
              (theirKey hash attack k a ob key masks)) (noFlights g w m)
          show 2^c * over L (fun fl' => fsum (g + (w + w)) m (fun key masks =>
            afterR ack (fun v x y ps => hitQ hash (next v x y) k ps fl')
              (modifyAt takeRound (none, none) j pool).2
              (tryView hash attack k a ob key masks) key
              (theirKey hash attack k a ob key masks))) (noFlights g w m) ≤ _
          rw [sw, ← fsum_scale]
          refine Nat.le_trans (fsum_mono (fun key masks =>
            hits_over hash c (next _ _ _) k _ L (rare.1 _ _ _) ap (holes2 _))) ?_
          rw [fsum_const]
          apply Nat.le_of_eq
          ac_rfl
  | e, _, q, .solo (r := r) j key tg caught next, k, pool, L, rare, ap, holes => by
    have holes2 : Holes (modifyAt takeSolo none j pool).2 L :=
      fun i hi => hole_solo i j pool (holes i hi)
    have ih := hits_over hash c next k _ L rare ap holes2
    rw [pow_land]
    cases hb : (modifyAt takeSolo none j pool).1 with
    | none =>
      have eq : ∀ fl : Flights g w m, hitQ hash (.solo j key tg caught next) k pool fl =
          roundSize (g + (w + w)) m *
            hitQ hash next k (modifyAt takeSolo none j pool).2 fl := by
        intro fl
        show trySolo _ _ _ _ _ (modifyAt takeSolo none j pool).1 _ = _
        rw [hb]
        rfl
      rw [over_congr eq, over_scale]
      exact scale_bound _ _ _ _ _ _ ih
    | some b =>
      by_cases ok : tag (hash k) b key = tg
      · have eq : ∀ fl : Flights g w m, hitQ hash (.solo j key tg caught next) k pool fl = 0 := by
          intro fl
          show trySolo _ _ _ _ _ (modifyAt takeSolo none j pool).1 _ = _
          rw [hb]
          exact ite_eq_left ok
        rw [over_congr eq, over_const, Nat.mul_zero, Nat.mul_zero]
        exact Nat.zero_le _
      · have eq : ∀ fl : Flights g w m, hitQ hash (.solo j key tg caught next) k pool fl =
            roundSize (g + (w + w)) m *
              hitQ hash next k (modifyAt takeSolo none j pool).2 fl := by
          intro fl
          show trySolo _ _ _ _ _ (modifyAt takeSolo none j pool).1 _ = _
          rw [hb]
          exact ite_eq_right ok
        rw [over_congr eq, over_scale]
        exact scale_bound _ _ _ _ _ _ ih
  | e, r, _, .probe (q := q) i test next, k, pool, L, rare, ap, holes => by
    have ih := hits_over hash c next k pool L rare.2 ap holes
    have eq : ∀ fl : Flights g w m, hitQ hash (.probe i test next) k pool fl =
        flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
          else 0) 0 (fl i) + hitQ hash next k pool fl := fun _ => rfl
    have first : 2^c * over L (fun fl : Flights g w m =>
        flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
          else 0) 0 (fl i)) (noFlights g w m) ≤
        (roundSize (g + (w + w)) m)^L.length * (roundSize (g + (w + w)) m)^(e + r) := by
      by_cases hm : i ∈ names L
      · obtain ⟨pre, b, post, eL, nin⟩ := mem_split L i hm
        subst eL
        have inner : ∀ fl' : Flights g w m, fsum (g + (w + w)) m (fun key masks =>
            flyStep (fun f => if test (outOf f.key) then (roundSize (g + (w + w)) m)^(e + r)
              else 0) 0 (upd fl' i (some ⟨b, key, masks⟩) i)) =
            fsum (g + (w + w)) m (fun key _ =>
              if test (outOf key) then (roundSize (g + (w + w)) m)^(e + r) else 0) := by
          intro fl'
          apply fsum_congr
          intro key masks
          rw [upd_same]
          rfl
        have len : (pre ++ (i, b) :: post).length = (pre ++ post).length + 1 := by
          rw [List.length_append, List.length_append, List.length_cons]
          rfl
        have dens := rare_count (w := w) (m := m) c test
          ((roundSize (g + (w + w)) m)^(e + r)) rare.1
        rw [over_pull i b post pre _ _ nin, over_congr inner, over_const, len, Nat.pow_succ]
        have a : 2^c * ((roundSize (g + (w + w)) m)^(pre ++ post).length *
            fsum (g + (w + w)) m (fun key _ =>
              if test (outOf key) then (roundSize (g + (w + w)) m)^(e + r) else 0)) =
            (roundSize (g + (w + w)) m)^(pre ++ post).length *
              (2^c * fsum (g + (w + w)) m (fun key _ =>
                if test (outOf key) then (roundSize (g + (w + w)) m)^(e + r) else 0)) := by
          ac_rfl
        rw [a, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ dens
      · rw [over_at i L _ (fun _ => 0) _ hm (fun fl' e' => by
          show flyStep _ 0 (fl' i) = 0
          rw [e']
          rfl), over_const, Nat.mul_zero, Nat.mul_zero]
        exact Nat.zero_le _
    rw [over_congr eq, over_add, Nat.mul_add, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih first

/-- The number of matches from the start of the game: for any hash key and mask stock the match
count `hitQ` (with repeats), multiplied by `2^c`, is at most `q` full counts. In fractions: the
match count is at most `q / 2^c` of all variants. The condition is that each test in the tree is
rare (`Rare`). -/
theorem hit_bound (hash : K → BitVec (g + (w + w)) → BitVec w) (c : Nat) {e r q : Nat}
    (T : QExp g w m e r q) (rare : Rare c T) (k : K) (pool : List (MCell w)) :
    2^c * hitQ hash T k pool (noFlights g w m) ≤ q * (roundSize (g + (w + w)) m)^(e + r) := by
  have h := hits_over hash c T k pool [] rare trivial (fun _ hm => nomatch hm)
  have e1 : (roundSize (g + (w + w)) m)^([] : List (Nat × BitVec w)).length *
      (roundSize (g + (w + w)) m)^(e + r) = (roundSize (g + (w + w)) m)^(e + r) := by
    show (roundSize (g + (w + w)) m)^0 * _ = _
    rw [Nat.pow_zero, Nat.one_mul]
  rw [e1] at h
  exact h

/-- The game with a stop at a match and the atomic game. For any hash key and mask stock the
count of the real game, multiplied by `2^c`, is at most the count of the atomic game of the
settled tree without comparisons (with the factors `2^c` and `roundSize^e`) plus `q` full
counts. -/
theorem probe_bound (hash : K → BitVec (g + (w + w)) → BitVec w) (c : Nat) {e r q : Nat}
    (T : QExp g w m e r q) (rare : Rare c T) (k : K) (pool : List (MCell w)) :
    2^c * flyQ hash T k pool (noFlights g w m) ≤
      2^c * ((roundSize (g + (w + w)) m)^e * realX hash (settle (mute T)) k pool) +
        q * (roundSize (g + (w + w)) m)^(e + r) := by
  have h1 := Nat.mul_le_mul_left (2^c) (flyQ_le hash T k pool (noFlights g w m))
  rw [Nat.mul_add, defer_exact] at h1
  exact Nat.le_trans h1 (Nat.add_le_add_left (hit_bound hash c T rare k pool) _)

end Hits

end Probe
end Retry
