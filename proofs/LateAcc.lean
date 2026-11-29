import Late

set_option autoImplicit false

/-!
# A late answer to the sender after an accepted attempt

Question. `Late.lean` defines a game in which the adversary chooses the string for Alice after
Bob's answer, if Bob rejected the attempt. After an accepted attempt the string there is set by
the rule `echo` at delivery. One case remained: a string chosen later, after an attempt that Bob
accepted — in particular accepted in modified form. There are two cases here: for the second a
bound on the count of the game is proved, for the first a statement about what the adversary
knows (`known_conf`). Everything said refers to the model; it is not a statement about the code
of the bench.

## Two cases

Bob accepted the attempt. On each route the adversary either shifted the key packet
(`Edit.shift`; a shift by zero means "did not touch") or replaced it entirely
(`Edit.overwrite`); the type `Edit` offers no other edits. Edits of tag shares do not enter the
analysis: Alice's string depends only on the key packets.

* **On no unread route is a packet replaced** (`swapped = false`). Then Alice's key differs
  from the key that Bob assembled by a correction `drift`: it is computed from what was read in
  flight and from the edits (`known_key`). Alice's confirmation string differs from Bob's
  string by a part of this correction (`known_conf`). The strategy got what was read when it
  was sent, chooses the edits itself, and the rule `echo` gets Bob's string as an argument.
  Hence the rule `echo` can assign Alice her own string already at delivery, as in the earlier
  game; later the adversary decides only whether to bring it and when (the step `confirm`). For
  such an attempt the game gives no late comparison.
* **On an unread route a packet is replaced** (`swapped = true`). Alice's key includes a packet
  that the adversary did not see and that did not reach Bob. A shift of this packet changes
  Alice's string and changes neither the packets read nor the key that Bob assembled. Alice's
  key also determines her tag shares and, through them, Bob's answer. The bound gets around
  this: it is given for the joint event "Bob accepted and the late answer matched"; in the count
  the attempt is counted as accepted for any tag shares, and the tag shares read do not depend
  on the tag (`Late.tags_avg`). The game `veilA` gives the adversary a late comparison for such
  an attempt. The condition of the bound is as in the secrecy theorems: in each send at most `m`
  routes out of `m + 1` are read.

## The game

`veilA` is the game `Late.veilL` with one addition. If Bob accepted attempt `i`, at its delivery
a packet on an unread route was replaced, Alice still waits for the attempt, and the rule `echo`
assigned her nothing for Bob's string, then the step `early i z` after delivery is a comparison
of the string `z` with Alice's confirmation string. The string `z` is chosen by the strategy at
the moment of the step.

* A match: the count equals the payoff `Mf`, the same as after a matched late answer to a
  rejected attempt: any bounded payoff, including "bad outcome in full".
* No match: the comparison is used up; there is no second one for this attempt.
* A restart of Alice clears all waits.
* The step costs one unit of the index `q`.

## What is proved

* `known_key`, `known_conf` — the first case: without a replacement on an unread route, Alice's
  key and string are obtained from the key and string assembled from the packets that reached
  Bob, by a correction computable from what was read and from the edits. For shifts by zero the
  correction is zero; this is a reading of the definition of `drift`, not stated as a separate
  lemma.
* `acc_upper`, `acc_lower` — the game `veilA` and the game `Late.veilL` with the same payoffs
  differ in both directions by at most the count of matched late answers after accepted
  attempts (`accG`). Condition: the payoffs are bounded.
* `acc_main`, `acc_hit_init` — this count, as a fraction of the number of variants of sends, is
  at most `(p + 3r) / 2^c` for every hash key and every mask reserve: `p` is the number of
  shared masks at the start, `r` is a bound on the number of deliveries, `c` is the length of
  the confirmation string. Condition: in each send at most `m` routes out of `m + 1` are read.
  The tag hash is an arbitrary function: the probability that Bob accepts a modified attempt
  does not enter the bound.
* `swap_avg`, `virtB_avg`, `start_avgA`, `air_splitA`, `pend_splitA`, `virtB_sum` — what this is
  obtained from: a shift of a replaced unread packet changes Alice's string and changes neither
  the packets read nor the key assembled by Bob; an attempt in flight and a wait are split off
  from the count; on each path the late answer matches at most one value of the string.
* `acc_tilt`, `acc_bound` — transfer: any bound for the game `Late.lateGame` from the start
  (a comparison of two worlds or an upper bound) gives a bound for the game `accGame` with the
  same strategy, block choice rule and payoffs, with an addition of `2 · (p + 3r)` and
  `p + 3r` in units of `1 / 2^(w+1)`. The units agree because in these statements
  `c = w + 1`.
* `acc_carry_sec`, `acc_last_bad` — the last session: `19r + 3q + 4 · (p + 3r)` for the
  comparison of two worlds and `11r + 2q + 2 · (p + 3r)` for a bad outcome. In both, late
  answers after a rejection and after an acceptance are counted separately, `p + 3r` per world.
* `acc_made`, `acc_made_bad` — a session in which the device composes the blocks: the bound for
  the game `Late.lateMade` is transferred to `accMade` with the same additions.
* `acc_counts` — examples on small parameters and on the boundaries of the rule.

## What the game definition does not give the adversary

* After an accepted attempt without a replacement on an unread route there is no late
  comparison. The basis is `known_conf`: the rule `echo` can assign Alice's string at delivery.
  This is a statement about what the adversary knows, not about the counts of games: there is no
  game here in which it defers the choice between strings known to it. What follows in the
  game: the adversary decides the fate of such an attempt at delivery. If the rule `echo`
  assigned nothing, it cannot bring a string later at all, not even the correct one. If it
  assigned one, later it decides only whether to take the step `confirm`. In the model the
  string assigned at delivery is reflected at once in the state of the game (the record "Alice
  got the confirmation" and her copy of the piece), while Alice's ledger changes at the step
  `confirm`; the earlier game is arranged the same way.
* After an accepted attempt with a replacement a late comparison exists only if at delivery the
  rule `echo` assigned Alice nothing for Bob's string. A string assigned at delivery excludes the
  late comparison, as in `Late.veilL` after a rejection.
* After a late answer that did not match, Alice's ledger in the game does not change; in a real
  device the wait is cleared. After a matched one the game is not played further: the count is
  given by the payoff.
* While the late answer has not matched, Alice's key of such an attempt is not used in the game:
  she did not get the confirmation, and her piece and new masks are not in the game. The
  auxiliary count `virtB` rests on this.
* The string `z` is compared with the entries of both wait lists, after a rejection and after
  an acceptance. When the game is played from the start there are no entries of the two kinds
  under one mask at the same time; this is not stated as a theorem and is not used in the
  proofs.

## What is not here

* A bound on the probability that Bob accepts a modified attempt: it is not needed here and not
  obtained. The bound on matched late answers holds also where the adversary knows the hash key.
* A bound on the conditional probability of a match given that Bob accepted: the joint event is
  bounded.
* Theorems on profiles and chains with these additions: `acc_tilt` and `acc_bound` apply to a
  bound for one session; there is no type of chains with a late answer, as in `Late.lean`.
* The bound is `(p + 3r) / 2^c` for each of the two kinds of late answers, not `r / 2^c`.
-/


namespace Retry
namespace LateAcc

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_mono cellsSum_add cellsSum_scale_left)
open Retry.Data
open Retry.Resume
open Retry.Defer (takeA takeFly)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (without)
open Retry.Await (mayStart inAir awaits confTest onHist)
open Retry.Veil
open Retry.Conceal
open Retry.Carry
open Retry.Supply
open Retry.Stage
open Retry.Chain
open Retry.Transfer
open Retry.Rule
open Retry.Ticket
open Retry.Rollover
open Retry.ChainBad
open Retry.Late

/-! ## Replacement of a packet on an unread route -/

section Swap

variable {L : Nat}

/-- On some unread route a packet is replaced entirely (`Edit.overwrite`). A shift of a packet
and any edit on a read route do not count as a replacement here. -/
def swapped : {n : Nat} → Tape Bool n → Tape (Edit L) n → Bool
  | _, .nil, .nil => false
  | _, .cons true taps, .cons _ es => swapped taps es
  | _, .cons false taps, .cons (.shift _) es => swapped taps es
  | _, .cons false _, .cons (.overwrite _) _ => true

/-- The correction to the key that the adversary computes from what was read in flight and from
its edits: the sum of the shifts and, on read routes with a replacement, of the differences
between the packet read and the one substituted. A replacement on an unread route is not part of
the correction. -/
def drift : {n : Nat} → Tape (Option (BitVec L)) n → Tape (Edit L) n → BitVec L
  | _, .nil, .nil => 0
  | _, .cons _ obs, .cons (.shift δ) es => δ ^^^ drift obs es
  | _, .cons (some p) obs, .cons (.overwrite y) es => (p ^^^ y) ^^^ drift obs es
  | _, .cons none obs, .cons (.overwrite _) es => drift obs es

end Swap


/-! ## What the adversary knows about Alice's key at delivery -/

section Known

variable {L : Nat}

theorem xor_keep (p q C D : BitVec L) : (p ^^^ q) ^^^ (C ^^^ D) = (p ^^^ C) ^^^ (q ^^^ D) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases p.getLsbD i <;> cases q.getLsbD i <;> cases C.getLsbD i <;> cases D.getLsbD i <;> rfl

theorem xor_swap (p y C D : BitVec L) : y ^^^ (C ^^^ D) = (p ^^^ C) ^^^ ((p ^^^ y) ^^^ D) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases p.getLsbD i <;> cases y.getLsbD i <;> cases C.getLsbD i <;> cases D.getLsbD i <;> rfl

theorem xor_zero_zero : (0 : BitVec L) = 0 ^^^ 0 := BitVec.xor_zero.symm

/-- If on no unread route a packet is replaced, Alice's key differs from the key that Bob
assembled by the correction `drift`: the adversary computes it at delivery from what was read in
flight and from its edits. A statement about sets of packets; it does not touch Bob's answer or
the hash. -/
theorem known_key : ∀ {n : Nat} (taps : Tape Bool n) (edits : Tape (Edit L) n)
    (P : Tape (BitVec L) n), swapped taps edits = false →
    combine (deliver edits P) = combine P ^^^ drift (observe taps P) edits
  | _, .nil, .nil, .nil, _ => xor_zero_zero
  | _, .cons true taps, .cons (.shift δ) es, .cons p ps, h => by
    have ih := known_key taps es ps h
    show (p ^^^ δ) ^^^ combine (deliver es ps) =
      (p ^^^ combine ps) ^^^ (δ ^^^ drift (observe taps ps) es)
    rw [ih]
    exact xor_keep p δ _ _
  | _, .cons true taps, .cons (.overwrite y) es, .cons p ps, h => by
    have ih := known_key taps es ps h
    show y ^^^ combine (deliver es ps) =
      (p ^^^ combine ps) ^^^ ((p ^^^ y) ^^^ drift (observe taps ps) es)
    rw [ih]
    exact xor_swap p y _ _
  | _, .cons false taps, .cons (.shift δ) es, .cons p ps, h => by
    have ih := known_key taps es ps h
    show (p ^^^ δ) ^^^ combine (deliver es ps) =
      (p ^^^ combine ps) ^^^ (δ ^^^ drift (observe taps ps) es)
    rw [ih]
    exact xor_keep p δ _ _
  | _, .cons false _, .cons (.overwrite _) _, .cons _ _, h =>
    Bool.noConfusion (show true = false from h)

/-- Shift of the packet on the first unread route where a packet is replaced. If there is no
such route, the set does not change. -/
def bumpSw : {n : Nat} → Tape Bool n → Tape (Edit L) n → BitVec L → Tape (BitVec L) n →
    Tape (BitVec L) n
  | _, .nil, .nil, _, .nil => .nil
  | _, .cons true taps, .cons _ es, y, .cons p ps => .cons p (bumpSw taps es y ps)
  | _, .cons false taps, .cons (.shift _) es, y, .cons p ps => .cons p (bumpSw taps es y ps)
  | _, .cons false _, .cons (.overwrite _) _, y, .cons p ps => .cons (p ^^^ y) ps

/-- The shift does not change the observations. -/
theorem observe_bumpSw : ∀ {n : Nat} (taps : Tape Bool n) (es : Tape (Edit L) n) (y : BitVec L)
    (P : Tape (BitVec L) n), observe taps (bumpSw taps es y P) = observe taps P
  | _, .nil, .nil, _, .nil => rfl
  | _, .cons true taps, .cons e es, y, .cons p ps => by
    show Tape.cons (some p) (observe taps (bumpSw taps es y ps)) =
      Tape.cons (some p) (observe taps ps)
    rw [observe_bumpSw taps es y ps]
  | _, .cons false taps, .cons (.shift δ) es, y, .cons p ps => by
    show Tape.cons none (observe taps (bumpSw taps es y ps)) = Tape.cons none (observe taps ps)
    rw [observe_bumpSw taps es y ps]
  | _, .cons false _, .cons (.overwrite _) _, _, .cons _ _ => rfl

/-- The shift does not change what Bob receives: the shifted packet is replaced. -/
theorem deliver_bumpSw : ∀ {n : Nat} (taps : Tape Bool n) (es : Tape (Edit L) n) (y : BitVec L)
    (P : Tape (BitVec L) n), deliver es (bumpSw taps es y P) = deliver es P
  | _, .nil, .nil, _, .nil => rfl
  | _, .cons true taps, .cons e es, y, .cons p ps => by
    show Tape.cons (e.apply p) (deliver es (bumpSw taps es y ps)) =
      Tape.cons (e.apply p) (deliver es ps)
    rw [deliver_bumpSw taps es y ps]
  | _, .cons false taps, .cons (.shift δ) es, y, .cons p ps => by
    show Tape.cons (p ^^^ δ) (deliver es (bumpSw taps es y ps)) =
      Tape.cons (p ^^^ δ) (deliver es ps)
    rw [deliver_bumpSw taps es y ps]
  | _, .cons false _, .cons (.overwrite _) _, _, .cons _ _ => rfl

/-- If on an unread route a packet is replaced, the shift shifts Alice's key. -/
theorem combine_bumpSw : ∀ {n : Nat} (taps : Tape Bool n) (es : Tape (Edit L) n) (y : BitVec L)
    (P : Tape (BitVec L) n), swapped taps es = true →
    combine (bumpSw taps es y P) = combine P ^^^ y
  | _, .nil, .nil, _, .nil, h => Bool.noConfusion (show false = true from h)
  | _, .cons true taps, .cons e es, y, .cons p ps, h => by
    show p ^^^ combine (bumpSw taps es y ps) = (p ^^^ combine ps) ^^^ y
    rw [combine_bumpSw taps es y ps h, BitVec.xor_assoc]
  | _, .cons false taps, .cons (.shift δ) es, y, .cons p ps, h => by
    show p ^^^ combine (bumpSw taps es y ps) = (p ^^^ combine ps) ^^^ y
    rw [combine_bumpSw taps es y ps h, BitVec.xor_assoc]
  | _, .cons false _, .cons (.overwrite _) _, y, .cons p ps, _ => by
    show (p ^^^ y) ^^^ combine ps = (p ^^^ combine ps) ^^^ y
    rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm y]

/-- The shift is a permutation of the sets of packets. -/
theorem mass_bumpSw : ∀ {n : Nat} (taps : Tape Bool n) (es : Tape (Edit L) n) (y : BitVec L)
    (H : Tape (BitVec L) n → Nat),
    mass (tapes (words L) n) (fun P => H (bumpSw taps es y P)) = mass (tapes (words L) n) H
  | 0, .nil, .nil, _, H => by
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, .cons true taps, .cons e es, y, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    apply mass_congr
    intro x
    exact mass_bumpSw taps es y (fun T => H (.cons x T))
  | n+1, .cons false taps, .cons (.shift δ) es, y, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    apply mass_congr
    intro x
    exact mass_bumpSw taps es y (fun T => H (.cons x T))
  | n+1, .cons false taps, .cons (.overwrite u) es, y, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    have e : ∀ x : BitVec L, mass (tapes (words L) n)
        (fun xs => H (bumpSw (.cons false taps) (.cons (.overwrite u) es) y (.cons x xs))) =
        (fun t => mass (tapes (words L) n) (fun xs => H (.cons t xs))) (y ^^^ x) := by
      intro x
      show mass (tapes (words L) n) (fun xs => H (.cons (x ^^^ y) xs)) =
        mass (tapes (words L) n) (fun xs => H (.cons (y ^^^ x) xs))
      rw [BitVec.xor_comm x y]
    rw [mass_congr _ e]
    exact xor_mass y (fun t => mass (tapes (words L) n) (fun xs => H (.cons t xs)))

/-- Shift of all unread packets: to the packet on an unread route its own difference from the set
`δs` is added; the packets read stay as they were. -/
def shiftT : {n : Nat} → Tape Bool n → Tape (BitVec L) n → Tape (BitVec L) n →
    Tape (BitVec L) n
  | _, .nil, .nil, .nil => .nil
  | _, .cons true taps, .cons _ δs, .cons p ps => .cons p (shiftT taps δs ps)
  | _, .cons false taps, .cons δ δs, .cons p ps => .cons (p ^^^ δ) (shiftT taps δs ps)

theorem observe_shiftT : ∀ {n : Nat} (taps : Tape Bool n) (δs P : Tape (BitVec L) n),
    observe taps (shiftT taps δs P) = observe taps P
  | _, .nil, .nil, .nil => rfl
  | _, .cons true taps, .cons _ δs, .cons p ps => by
    show Tape.cons (some p) (observe taps (shiftT taps δs ps)) =
      Tape.cons (some p) (observe taps ps)
    rw [observe_shiftT taps δs ps]
  | _, .cons false taps, .cons δ δs, .cons p ps => by
    show Tape.cons none (observe taps (shiftT taps δs ps)) = Tape.cons none (observe taps ps)
    rw [observe_shiftT taps δs ps]

/-- For given differences the shift is a permutation of the sets of packets. -/
theorem mass_shiftT : ∀ {n : Nat} (taps : Tape Bool n) (δs : Tape (BitVec L) n)
    (H : Tape (BitVec L) n → Nat),
    mass (tapes (words L) n) (fun P => H (shiftT taps δs P)) = mass (tapes (words L) n) H
  | 0, .nil, .nil, H => by
    rw [mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, .cons true taps, .cons _ δs, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    apply mass_congr
    intro x
    exact mass_shiftT taps δs (fun T => H (.cons x T))
  | n+1, .cons false taps, .cons δ δs, H => by
    rw [mass_tapes, mass_tapes (words L) n H]
    have e : ∀ x : BitVec L, mass (tapes (words L) n)
        (fun xs => H (shiftT (.cons false taps) (.cons δ δs) (.cons x xs))) =
        (fun t => mass (tapes (words L) n) (fun xs => H (.cons t (shiftT taps δs xs))))
          (δ ^^^ x) := by
      intro x
      show mass (tapes (words L) n) (fun xs => H (.cons (x ^^^ δ) (shiftT taps δs xs))) =
        mass (tapes (words L) n) (fun xs => H (.cons (δ ^^^ x) (shiftT taps δs xs)))
      rw [BitVec.xor_comm x δ]
    rw [mass_congr _ e,
      xor_mass δ (fun t => mass (tapes (words L) n) (fun xs => H (.cons t (shiftT taps δs xs))))]
    apply mass_congr
    intro x
    exact mass_shiftT taps δs (fun T => H (.cons x T))

/-- Shifting one difference and shifting all unread packets commute. -/
theorem shiftT_bumpSw : ∀ {n : Nat} (taps : Tape Bool n) (es : Tape (Edit L) n) (y : BitVec L)
    (δs P : Tape (BitVec L) n),
    shiftT taps (bumpSw taps es y δs) P = bumpSw taps es y (shiftT taps δs P)
  | _, .nil, .nil, _, .nil, .nil => rfl
  | _, .cons true taps, .cons e es, y, .cons δ δs, .cons p ps => by
    show Tape.cons p (shiftT taps (bumpSw taps es y δs) ps) =
      Tape.cons p (bumpSw taps es y (shiftT taps δs ps))
    rw [shiftT_bumpSw taps es y δs ps]
  | _, .cons false taps, .cons (.shift u) es, y, .cons δ δs, .cons p ps => by
    show Tape.cons (p ^^^ δ) (shiftT taps (bumpSw taps es y δs) ps) =
      Tape.cons (p ^^^ δ) (bumpSw taps es y (shiftT taps δs ps))
    rw [shiftT_bumpSw taps es y δs ps]
  | _, .cons false taps, .cons (.overwrite u) es, y, .cons δ δs, .cons p ps => by
    show Tape.cons (p ^^^ (δ ^^^ y)) (shiftT taps δs ps) =
      Tape.cons ((p ^^^ δ) ^^^ y) (shiftT taps δs ps)
    rw [BitVec.xor_assoc]

end Known


section Game

variable {K : Type} {d v w c m : Nat}

/-- The list of waits after accepted attempts, after the delivery of the attempt under mask `i`.
The entry `(i, x)` appears when Bob accepted the attempt (`acc`), on an unread route a packet is
replaced (`fresh`), Alice still waits for the attempt (`lostHere = false`), the rule `echo`
assigned her nothing for Bob's string (`quiet`), and the entry is not forbidden
(`muted = false`). The string `x` in the games of this module is Alice's confirmation string. -/
def pbLand (i : Nat) (acc fresh lostHere quiet muted : Bool) (x : BitVec c) (pb : Pending c) :
    Pending c :=
  if acc && fresh && !lostHere && quiet && !muted then (i, x) :: pb else pb


/-- The game with a late answer, also after an accepted attempt. The steps and strategies are
those of `Late.veilL`. There is one addition, visible in three places of the definition: at
delivery the list `pb` is updated; the step `early i z` after delivery compares `z` also with
the entry of `pb`; a restart of Alice clears `pb` as well.

If Bob accepted attempt `i`, at its delivery on an unread route a packet was replaced, Alice
still waits for the attempt, and the rule `echo` assigned her nothing for Bob's string, then the
step `early i z` after delivery is a comparison of `z` with Alice's confirmation string, one per
attempt. A match: the count equals `Mf`, as after a matched late answer to a rejection. No match:
the comparison is used up.

The list `pb` holds the waits after accepted attempts; `pa` holds those after rejections, as in
`veilL`. The list `mu` forbids entries of both kinds. The string `z` is compared with the entries
of both lists. When the game is played from the start there are no entries of the two kinds under
one mask at the same time; this is not stated as a theorem and is not used in the proofs. -/

def veilA {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Pending c → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _, _, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pa, mu, pb =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilA hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
        else
          veilA hash h txt Lf Cf Mf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pa mu pb)
      (veilA hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu, pb =>
    veilA hash h txt Lf Cf Mf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl, pa, mu, pb =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilA hash h txt Lf Cf Mf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) pa
              (without i mu) pb)
        0
    else veilA hash h txt Lf Cf Mf k s mm air lost g st hist refused pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu, pb =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilA hash h txt Lf Cf Mf k
          (step s (.attempt i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)))
          ((i, if (vEcho (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
              else none) :: mm)
          (without i air) (without i lost)
          (g.tried s i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool)
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))
          (Defer.upd fl i none)
          (paLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (lost.contains i) (echo false none).isNone (mu.contains i)
            (confOf (d := d) (v := v) (outOf (combine f.packets))) pa)
          (without i mu)
          (pbLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (swapped f.taps edits) (lost.contains i)
            (echo true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone
            (mu.contains i) (confOf (d := d) (v := v) (outOf (combine f.packets))) pb)) 0
    else veilA hash h txt Lf Cf Mf k s mm air lost g st hist absent pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu, pb =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilA hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
        (veilA hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
    else
      feed (paFind i pb)
        (fun y => if z = y then Mf e (.early i z) k s mm air lost g st hist next pool fl
          else feed (paFind i pa)
            (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
              else veilA hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl
                (paDrop i pa) mu (paDrop i pb))
            (veilA hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl pa mu
              (paDrop i pb)))
        (feed (paFind i pa)
          (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
            else veilA hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl
              (paDrop i pa) mu pb)
          (veilA hash h txt Lf Cf Mf k s mm air lost g st hist next pool fl pa mu pb))
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu, pb =>
    feed (memoFind i mm)
      (fun ok => veilA hash h txt Lf Cf Mf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu pb)
      (veilA hash h txt Lf Cf Mf k s mm air lost g st hist (next false) pool fl pa mu pb)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu, _ =>
    veilA hash h txt Lf Cf Mf k (step s .restartA) mm air air g st hist next pool fl [] mu []
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu, pb =>
    veilA hash h txt Lf Cf Mf k (step s .restartB) mm air lost g st hist next pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu, pb =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilA hash h txt Lf Cf Mf k (step s (.stray i)) mm air lost g st hist next rest fl pa mu pb)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The count of matched late answers after accepted attempts. The course is as in `veilA`; the
payoffs are zero, and there is no list of waits after rejections: late answers to rejected
attempts are not compared and do not stop the count. A leaf, a matched early answer and an
accepted adversary's own sending give zero. A matched late answer to an entry of the list
`pb` gives `B` per variant of the remaining sends; the count ends on it. -/

def accG {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (B : Nat) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Nat
  | _, _, _, _, _, _, _, _, _, _, .done, _, _, _, _ => 0
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pb, mu =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          accG hash h txt B k s mm air lost g st hist (next (0, 0)) pool fl pb mu
        else
          accG hash h txt B k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pb mu)
      (accG hash h txt B k s mm air lost g st hist (next (0, 0)) pool fl pb mu)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pb, mu =>
    accG hash h txt B k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pb mu
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl, pb, mu =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            accG hash h txt B k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) pb
              (without i mu))
        0
    else accG hash h txt B k s mm air lost g st hist refused pool fl pb mu
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pb, mu =>
    if inAir s air i then
      feed (fl i) (fun f =>
        accG hash h txt B k
          (step s (.attempt i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)))
          ((i, if (vEcho (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains i) echo
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
              else none) :: mm)
          (without i air) (without i lost)
          (g.tried s i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) i pool)
            (vAck (lost.contains i) echo
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))
          (Defer.upd fl i none)
          (pbLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (swapped f.taps edits) (lost.contains i)
            (echo true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone
            (mu.contains i) (confOf (d := d) (v := v) (outOf (combine f.packets))) pb)
          (without i mu)) 0
    else accG hash h txt B k s mm air lost g st hist absent pool fl pb mu
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pb, mu =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            0
          else accG hash h txt B k s mm air (i :: lost) g st hist next pool fl pb mu)
        (accG hash h txt B k s mm air (i :: lost) g st hist next pool fl pb mu)
    else
      feed (paFind i pb)
        (fun x => if z = x then B * (veilSize (((d + v) + c) + (w + w)) w m)^e
          else accG hash h txt B k s mm air lost g st hist next pool fl (paDrop i pb) mu)
        (accG hash h txt B k s mm air lost g st hist next pool fl pb mu)
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pb, mu =>
    feed (memoFind i mm)
      (fun ok => accG hash h txt B k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pb mu)
      (accG hash h txt B k s mm air lost g st hist (next false) pool fl pb mu)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu =>
    accG hash h txt B k (step s .restartA) mm air air g st hist next pool fl [] mu
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pb, mu =>
    accG hash h txt B k (step s .restartB) mm air lost g st hist next pool fl pb mu
  | _, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pb, mu =>
    trySolo 0
      (fun rest =>
        accG hash h txt B k (step s (.stray i)) mm air lost g st hist next rest fl pb mu)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The count of a matched late answer to attempt `i`, which is still in flight, if it is counted
as accepted. The course is as in `accG` without the list of waits, the payoffs are zero; the
treatment of attempt `i` differs.

* At its delivery, if Alice still waits, on an unread route a packet is replaced, and the rule
  `echo` assigned nothing for Bob's string, the count equals `Late.hitL` from the state that
  acceptance gives — whatever Bob's real answer and whatever the tag shares. Otherwise the count
  is zero.
* In this state Alice's piece and her key for new masks are replaced by zero: she did not get
  the confirmation, and the game does not read them. The memo says "nothing assigned".
* An early answer to attempt `i` in flight counts as not matched.
* The function gets the read routes `tp` and the packets `pk` of the attempt separately. It does
  not read the entry of the attempt table under number `i`: only that it is there.

The string `x` is the one that the late answer is compared with; for a real attempt it is its
confirmation string. -/

def virtB {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (tp : Tape Bool (m+1)) (pk : Tape (BitVec (((d + v) + c) + (w + w))) (m+1)) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → VPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | _, _, _, _, _, _, _, _, _, _, .done, _, _ => 0
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed (txt j s st)
      (fun y =>
        if !holdsA s n && aliceSends toBob s n then
          virtB hash h txt B i x tp pk k s mm air lost g st hist (next (0, 0)) pool fl
        else
          virtB hash h txt B i x tp pk k s mm air lost g (stepSend h n y st).2 hist
            (next (stepSend h n y st).1) pool fl)
      (virtB hash h txt B i x tp pk k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    virtB hash h txt B i x tp pk k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start j taps next refused, pool, fl =>
    if mayStart s air j then
      feed (look (none, none) j pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            virtB hash h txt B i x tp pk k s mm (j :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
              (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)))
        0
    else virtB hash h txt B i x tp pk k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land j edits tagEdits echo next absent, pool, fl =>
    if inAir s air j then
      feed (fl j) (fun f =>
        if j = i then
          (if !lost.contains j && swapped tp edits &&
              (echo true (some (confOf (d := d) (v := v)
                (outOf (combine (deliver edits pk)))))).isNone then
            hitL hash h txt B i x k (step s (.attempt j true)) ((j, none) :: mm)
              (without j air) (without j lost) (g.tried s j true)
              (vGrow st false true 0 (chunkOf (outOf (combine (deliver edits pk))))
                (some (confOf (d := d) (v := v) (outOf (combine (deliver edits pk))))))
              hist
              (next true (some (confOf (d := d) (v := v) (outOf (combine (deliver edits pk))))))
              (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool) false true
                (0 : BitVec (((d + v) + c) + (w + w))) (combine (deliver edits pk)))
              (Defer.upd fl j none)
          else 0)
        else
        virtB hash h txt B i x tp pk k
          (step s (.attempt j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)))
          ((j, if (vEcho (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains j) echo
                (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
              else none) :: mm)
          (without j air) (without j lost)
          (g.tried s j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (chunkOf (outOf (combine f.packets)))
            (chunkOf (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          hist
          (next (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (vReply (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))))
          (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool)
            (vAck (lost.contains j) echo
              (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) j pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) j pool).2 f edits tagEdits))
          (Defer.upd fl j none)) 0
    else virtB hash h txt B i x tp pk k s mm air lost g st hist absent pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .early j z next, pool, fl =>
    if awaits air lost j then
      feed (fl j)
        (fun f => if (if j = i then false
              else confTest (d := d) (v := v) z (outOf (combine f.packets))) then 0
          else virtB hash h txt B i x tp pk k s mm air (j :: lost) g st hist next pool fl)
        (virtB hash h txt B i x tp pk k s mm air (j :: lost) g st hist next pool fl)
    else virtB hash h txt B i x tp pk k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm j next, pool, fl =>
    feed (memoFind j mm)
      (fun ok => virtB hash h txt B i x tp pk k (step s (.confirm j ok)) mm air lost
        (g.answered toBob s j ok st.cells) st hist (next (gives s j ok)) pool fl)
      (virtB hash h txt B i x tp pk k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    virtB hash h txt B i x tp pk k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    virtB hash h txt B i x tp pk k (step s .restartB) mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .solo j key tg next, pool, fl =>
    trySolo 0
      (fun rest =>
        virtB hash h txt B i x tp pk k (step s (.stray j)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) j pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) j pool)

/-! ### Wait lists and the state after acceptance -/

theorem pbLand_muted (j : Nat) (a f l q : Bool) (y : BitVec c) (pb : Pending c) :
    pbLand j a f l q true y pb = pb := by
  cases a <;> cases f <;> cases l <;> cases q <;> rfl

/-- Delivery without a prohibition: either Bob accepted, a packet on an unread route is
replaced, Alice waited, the adversary assigned her nothing, and the wait appeared; or the list
is unchanged. -/
theorem pbLand_split (j : Nat) (a f l q : Bool) (y : BitVec c) (pb : Pending c) :
    (a = true ∧ f = true ∧ l = false ∧ q = true ∧
        pbLand j a f l q false y pb = (j, y) :: pb) ∨
      pbLand j a f l q false y pb = pb := by
  cases a <;> cases f <;> cases l <;> cases q <;>
    first
    | exact Or.inr rfl
    | exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mid_landB (i : Nat) (x : BitVec c) (pb1 pb2 : Pending c) (hM : Mid i x pb1 pb2)
    (j : Nat) (a f l q mt : Bool) (y : BitVec c) :
    Mid i x (pbLand j a f l q mt y pb1) (pbLand j a f l q mt y pb2) := by
  obtain ⟨pre, post, hp, e1, e2⟩ := hM
  unfold pbLand
  split
  · exact ⟨(j, y) :: pre, post, hp, by rw [e1]; rfl, by rw [e2]; rfl⟩
  · exact ⟨pre, post, hp, e1, e2⟩

theorem paFind_landB (i j : Nat) (hne : j ≠ i) (a f l q mt : Bool) (y : BitVec c)
    (pb : Pending c) (hp : paFind i pb = none) :
    paFind i (pbLand j a f l q mt y pb) = none := by
  unfold pbLand
  split
  · show (if j = i then some y else paFind i pb) = none
    rw [ite_eq_right hne]
    exact hp
  · exact hp

/-- The key on Bob's side, if he accepted the attempt: the one he assembled. -/
theorem vTheir_acc (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (k : K)
    (ob : Option (BitVec w)) (f : VFlight (((d + v) + c) + (w + w)) w m)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1)) (tagEdits : Tape (Edit w) (m+1))
    (hA : vAcc hash k ob f edits tagEdits = true) :
    vTheir hash k ob f edits tagEdits = combine (deliver edits f.packets) := by
  unfold vTheir
  rw [hA]
  rfl

theorem echo_none (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (b : BitVec ((d + v) + c))
    (hq : (echo true (some (confOf b))).isNone = true) : echo true (some (confOf b)) = none := by
  cases hh : echo true (some (confOf b)) with
  | none => rfl
  | some u =>
    rw [hh] at hq
    exact absurd hq (fun e => nomatch e)

theorem vEcho_accq (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (b : BitVec ((d + v) + c))
    (hq : (echo true (some (confOf b))).isNone = true) :
    vEcho false echo true (vReply true b) = none := by
  show echo true (some (confOf b)) = none
  exact echo_none echo b hq

theorem vAck_accq (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (a b : BitVec ((d + v) + c))
    (hq : (echo true (some (confOf b))).isNone = true) : vAck false echo true a b = false := by
  show decide (vEcho false echo true (vReply true b) = some (confOf a)) = false
  rw [vEcho_accq echo b hq]
  rfl

/-! ## The game with a late answer after acceptance and the earlier game -/

/-- Upper bound. The count of the game `veilA` is at most the count of the game `Late.veilL` with
the same payoffs plus the count of matched late answers after accepted attempts. Condition: the
payoff after a matched late answer is bounded by the number `B`. Holds for any state, reserve
and lists. -/
theorem acc_upper (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hM : Bounded B Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilA hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb ≤
        veilL hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu +
          accG hash h txt B k s mm air lost g st hist P pool fl pb mu
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.le_add_right _ _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (acc_upper hash h txt B Lf Cf Mf hM k (next (0, 0)) s mm air lost g st hist pool fl pa
        mu pb)
    split
    · exact acc_upper hash h txt B Lf Cf Mf hM k (next (0, 0)) s mm air lost g st hist pool
        fl pa mu pb
    · exact acc_upper hash h txt B Lf Cf Mf hM k _ s mm air lost g _ hist pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_upper hash h txt B Lf Cf Mf hM k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb => by
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact acc_upper hash h txt B Lf Cf Mf hM k _ s mm (j :: air) lost g st hist _ _ pa _ pb
    · exact acc_upper hash h txt B Lf Cf Mf hM k refused s mm air lost g st hist pool fl pa
        mu pb
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, pb => by
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact acc_upper hash h txt B Lf Cf Mf hM k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact acc_upper hash h txt B Lf Cf Mf hM k absent s mm air lost g st hist pool fl pa
        mu pb
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (acc_upper hash h txt B Lf Cf Mf hM k next s mm air (j :: lost) g st hist pool fl pa
          mu pb)
      split
      · exact Nat.le_add_right _ _
      · exact acc_upper hash h txt B Lf Cf Mf hM k next s mm air (j :: lost) g st hist pool
          fl pa mu pb
    · cases hb : paFind j pb with
      | none =>
        simp only [feed]
        refine feed_le_side _ _ _ _ _ _ (fun x => ?_)
          (acc_upper hash h txt B Lf Cf Mf hM k next s mm air lost g st hist pool fl pa mu
            pb)
        split
        · exact Nat.le_add_right _ _
        · exact acc_upper hash h txt B Lf Cf Mf hM k next s mm air lost g st hist pool fl _
            mu pb
      | some y =>
        simp only [feed]
        by_cases hz : z = y
        · rw [ite_eq_left hz, ite_eq_left hz]
          exact Nat.le_trans (hM _ _ _ _ k s mm air lost g st hist next pool fl)
            (Nat.le_add_left _ _)
        · rw [ite_eq_right hz, ite_eq_right hz]
          refine feed_le_side _ _ _ _ _ _ (fun x => ?_)
            (acc_upper hash h txt B Lf Cf Mf hM k next s mm air lost g st hist pool fl pa mu
              _)
          split
          · exact Nat.le_add_right _ _
          · exact acc_upper hash h txt B Lf Cf Mf hM k next s mm air lost g st hist pool fl
              _ mu _
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => acc_upper hash h txt B Lf Cf Mf hM k _ _ mm air lost _ st hist pool fl pa mu
        pb)
      (acc_upper hash h txt B Lf Cf Mf hM k (next false) s mm air lost g st hist pool fl pa
        mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_upper hash h txt B Lf Cf Mf hM k next _ mm air air g st hist pool fl [] mu []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_upper hash h txt B Lf Cf Mf hM k next _ mm air lost g st hist pool fl pa mu pb
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _)
      (fun rest => acc_upper hash h txt B Lf Cf Mf hM k next _ mm air lost g st hist rest fl
        pa mu pb)

/-- Lower bound. The count of the game `Late.veilL` is at most the count of the game `veilA` with
the same payoffs plus the count of matched late answers after accepted attempts. Condition: all
payoffs are bounded by the number `B`. -/
theorem acc_lower (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : Bounded B Cf) (hM : Bounded B Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilL hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu ≤
        veilA hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb +
          accG hash h txt B k s mm air lost g st hist P pool fl pb mu
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.le_add_right _ _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (acc_lower hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist pool
        fl pa mu pb)
    split
    · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist
        pool fl pa mu pb
    · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ hist pool fl pa mu
        pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_lower hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb => by
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact acc_lower hash h txt B Lf Cf Mf hL hC hM k _ s mm (j :: air) lost g st hist _ _
        pa _ pb
    · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k refused s mm air lost g st hist pool
        fl pa mu pb
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pa, mu, pb => by
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact acc_lower hash h txt B Lf Cf Mf hL hC hM k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k absent s mm air lost g st hist pool
        fl pa mu pb
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    have bd := veilL_le hash h txt B Lf Cf Mf hL hC hM k (.early j z next) s mm air lost g st
      hist pool fl pa mu
    simp only [veilL] at bd
    simp only [veilA, veilL, accG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air (j :: lost) g st hist pool
          fl pa mu pb)
      split
      · exact Nat.le_add_right _ _
      · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air (j :: lost) g st hist
          pool fl pa mu pb
    · rename_i hna
      rw [ite_eq_right hna] at bd
      cases hb : paFind j pb with
      | none =>
        simp only [feed]
        refine feed_le_side _ _ _ _ _ _ (fun x => ?_)
          (acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl pa
            mu pb)
        split
        · exact Nat.le_add_right _ _
        · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool
            fl _ mu pb
      | some y =>
        simp only [feed]
        by_cases hz : z = y
        · rw [ite_eq_left hz, ite_eq_left hz]
          exact Nat.le_trans bd (Nat.le_add_left _ _)
        · rw [ite_eq_right hz, ite_eq_right hz]
          refine feed_le_side _ _ _ _ _ _ (fun x => ?_)
            (acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl
              pa mu _)
          split
          · exact Nat.le_add_right _ _
          · exact acc_lower hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist
              pool fl _ mu _
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => acc_lower hash h txt B Lf Cf Mf hL hC hM k _ _ mm air lost _ st hist pool fl
        pa mu pb)
      (acc_lower hash h txt B Lf Cf Mf hL hC hM k (next false) s mm air lost g st hist pool
        fl pa mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_lower hash h txt B Lf Cf Mf hL hC hM k next _ mm air air g st hist pool fl []
      mu []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact acc_lower hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa
      mu pb
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA, veilL, accG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _)
      (fun rest => acc_lower hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist
        rest fl pa mu pb)


/-! ## The count of matched late answers after acceptance: one attempt -/

/-- The count of matched late answers after accepted attempts with an extra wait `(i, x)` is at
most the count without it plus the count of a match for this wait. -/
theorem pend_splitA (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat) (x : BitVec c)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pb1 pb2 : Pending c) (mu : List Nat),
      Mid i x pb1 pb2 →
      accG hash h txt B k s mm air lost g st hist P pool fl pb1 mu ≤
        accG hash h txt B k s mm air lost g st hist P pool fl pb2 mu +
          hitL hash h txt B i x k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (pend_splitA hash h txt B i x k (next (0, 0)) s mm air lost g st hist pool fl pb1 pb2
        mu hM)
    split
    · exact pend_splitA hash h txt B i x k (next (0, 0)) s mm air lost g st hist pool fl pb1
        pb2 mu hM
    · exact pend_splitA hash h txt B i x k _ s mm air lost g _ hist pool fl pb1 pb2 mu hM
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    exact pend_splitA hash h txt B i x k _ s mm air lost g _ _ pool fl pb1 pb2 mu hM
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu,
      hM => by
    simp only [accG, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact pend_splitA hash h txt B i x k _ s mm (j :: air) lost g st hist _ _ pb1 pb2 _ hM
    · exact pend_splitA hash h txt B i x k refused s mm air lost g st hist pool fl pb1 pb2 mu
        hM
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact pend_splitA hash h txt B i x k _ _ _ _ _ _ _ hist _ _ _ _ _
        (mid_landB i x pb1 pb2 hM j _ _ _ _ _ _)
    · exact pend_splitA hash h txt B i x k absent s mm air lost g st hist pool fl pb1 pb2 mu
        hM
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (pend_splitA hash h txt B i x k next s mm air (j :: lost) g st hist pool fl pb1 pb2
          mu hM)
      split
      · exact Nat.zero_le _
      · exact pend_splitA hash h txt B i x k next s mm air (j :: lost) g st hist pool fl pb1
          pb2 mu hM
    · by_cases hj : j = i
      · rw [ite_eq_left hj]
        rw [hj]
        rcases mid_self i x pb1 pb2 hM with ⟨f1, f2, dr⟩ | ⟨y, f1, f2, dr⟩
        · rw [f1, f2]
          show (if z = x then _ else _) ≤ _ + (if z = x then _ else _)
          split
          · exact Nat.le_add_left _ _
          · rw [dr]
            exact Nat.le_add_right _ _
        · rw [f1, f2]
          show (if z = y then _ else _) ≤ (if z = y then _ else _) + _
          split
          · exact Nat.le_add_right _ _
          · rw [dr]
            exact Nat.le_add_right _ _
      · rw [ite_eq_right hj, mid_find i x pb1 pb2 hM j hj]
        refine feed_le_side _ _ _ _ _ _ (fun y => ?_)
          (pend_splitA hash h txt B i x k next s mm air lost g st hist pool fl pb1 pb2 mu hM)
        split
        · exact Nat.le_add_right _ _
        · exact pend_splitA hash h txt B i x k next s mm air lost g st hist pool fl _ _ mu
            (mid_drop i x pb1 pb2 hM j hj)
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => pend_splitA hash h txt B i x k _ _ mm air lost _ st hist pool fl pb1 pb2 mu
        hM)
      (pend_splitA hash h txt B i x k (next false) s mm air lost g st hist pool fl pb1 pb2 mu
        hM)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    exact Nat.le_add_right _ _
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    exact pend_splitA hash h txt B i x k next _ mm air lost g st hist pool fl pb1 pb2 mu hM
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pb1, pb2, mu, hM => by
    simp only [accG, hitL]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)
      (fun rest => pend_splitA hash h txt B i x k next _ mm air lost g st hist rest fl pb1
        pb2 mu hM)

/-- Attempt `i` is in flight, and a wait for it is not forbidden. The count of matched late
answers after accepted attempts is at most the count of the game in which the wait for this
attempt is forbidden, plus the count `virtB`: what its wait would give if it were counted as
accepted, for any tag shares. Conditions: in the attempt table under number `i` stands attempt
`f`; there is no wait for `i` in the list; the entry for `i` is not forbidden. In the attempt
table of the function `virtB`, in place of `i` stands an arbitrary attempt `f0`: the function
gets the read routes and the packets of attempt `f` separately. -/
theorem air_splitA (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat)
    (f f0 : VFlight (((d + v) + c) + (w + w)) w m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pb : Pending c) (mu : List Nat),
      mu.contains i = false → paFind i pb = none → fl i = some f →
      accG hash h txt B k s mm air lost g st hist P pool fl pb mu ≤
        accG hash h txt B k s mm air lost g st hist P pool fl pb (i :: mu) +
          virtB hash h txt B i (confOf (d := d) (v := v) (outOf (combine f.packets))) f.taps
            f.packets k s mm air lost g st hist P pool (Defer.upd fl i (some f0))
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb, hfl => by
    simp only [accG, virtB]
    refine feed_le_add _ _ _ _ _ _ _ (fun y => ?_)
      (air_splitA hash h txt B i f f0 k (next (0, 0)) s mm air lost g st hist pool fl pb mu
        hmu hpb hfl)
    split
    · exact air_splitA hash h txt B i f f0 k (next (0, 0)) s mm air lost g st hist pool fl pb
        mu hmu hpb hfl
    · exact air_splitA hash h txt B i f f0 k _ s mm air lost g _ hist pool fl pb mu hmu hpb
        hfl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    exact air_splitA hash h txt B i f f0 k _ s mm air lost g _ _ pool fl pb mu hmu hpb hfl
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu,
      hpb, hfl => by
    simp only [accG, virtB]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      by_cases hj : j = i
      · rw [hj, without_head]
        exact Nat.le_add_right _ _
      · rw [without_cons_ne i j mu (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some f0) _ (fun hh => hj hh.symm)]
        refine air_splitA hash h txt B i f f0 k _ s mm (j :: air) lost g st hist _ _ pb _
          (without_keeps_out i j mu hmu) hpb ?_
        rw [Defer.upd_other fl j i _ (fun hh => hj hh.symm)]
        exact hfl
    · exact air_splitA hash h txt B i f f0 k refused s mm air lost g st hist pool fl pb mu
        hmu hpb hfl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool, fl,
      pb, mu, hmu, hpb, hfl => by
    simp only [accG, virtB]
    split
    · by_cases hj : j = i
      · rw [hj, Defer.upd_same, hfl]
        simp only [feed]
        rw [ite_eq_left True.intro, contains_head, hmu, pbLand_muted, without_head]
        rcases pbLand_split i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
          (swapped f.taps edits) (lost.contains i)
          (echo true (some (confOf (d := d) (v := v)
            (outOf (combine (deliver edits f.packets)))))).isNone
          (confOf (d := d) (v := v) (outOf (combine f.packets))) pb
          with ⟨hA, hS, hL, hQ, hP⟩ | hP
        · rw [hP]
          refine Nat.le_trans (pend_splitA hash h txt B i
            (confOf (d := d) (v := v) (outOf (combine f.packets))) k _ _ _ _ _ _ _ hist _ _ _
            pb _ ⟨[], pb, hpb, rfl, rfl⟩) ?_
          refine Nat.add_le_add (Nat.le_refl _) (Nat.le_of_eq ?_)
          rw [ite_eq_left (show (!lost.contains i && swapped f.taps edits &&
            (echo true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone) = true by
            rw [hL, hS, hQ]; rfl)]
          rw [vTheir_acc hash k _ f edits tagEdits hA, hA, hL, vEcho_accq echo _ hQ,
            Defer.upd_idem]
          simp only [vAck_accq echo _ _ hQ]
          rfl
        · rw [hP]
          exact Nat.le_add_right _ _
      · rw [Defer.upd_other fl i j _ hj]
        refine feed_le_add _ _ _ _ _ _ _ (fun fj => ?_) (Nat.zero_le _)
        rw [ite_eq_right hj, contains_cons_ne i j mu hj,
          without_cons_ne i j mu (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some f0) none (fun hh => hj hh.symm)]
        refine air_splitA hash h txt B i f f0 k _ _ _ _ _ _ _ hist _ _ _ _
          (without_keeps_out i j mu hmu) (paFind_landB i j hj _ _ _ _ _ _ pb hpb) ?_
        rw [Defer.upd_other fl j i none (fun hh => hj hh.symm)]
        exact hfl
    · exact air_splitA hash h txt B i f f0 k absent s mm air lost g st hist pool fl pb mu hmu
        hpb hfl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    split
    · by_cases hj : j = i
      · rw [hj, Defer.upd_same, hfl]
        simp only [feed]
        rw [ite_eq_left True.intro, ite_eq_right Bool.false_ne_true]
        split
        · exact Nat.zero_le _
        · exact air_splitA hash h txt B i f f0 k next s mm air (i :: lost) g st hist pool fl
            pb mu hmu hpb hfl
      · rw [Defer.upd_other fl i j _ hj]
        refine feed_le_add _ _ _ _ _ _ _ (fun fj => ?_)
          (air_splitA hash h txt B i f f0 k next s mm air (j :: lost) g st hist pool fl pb mu
            hmu hpb hfl)
        rw [ite_eq_right hj]
        split
        · exact Nat.zero_le _
        · exact air_splitA hash h txt B i f f0 k next s mm air (j :: lost) g st hist pool fl
            pb mu hmu hpb hfl
    · refine feed_le_side _ _ _ _ _ _ (fun y => ?_)
        (air_splitA hash h txt B i f f0 k next s mm air lost g st hist pool fl pb mu hmu hpb
          hfl)
      split
      · exact Nat.le_add_right _ _
      · exact air_splitA hash h txt B i f f0 k next s mm air lost g st hist pool fl _ mu hmu
          (paFind_drop_none i j pb hpb) hfl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => air_splitA hash h txt B i f f0 k _ _ mm air lost _ st hist pool fl pb mu hmu
        hpb hfl)
      (air_splitA hash h txt B i f f0 k (next false) s mm air lost g st hist pool fl pb mu
        hmu hpb hfl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    exact air_splitA hash h txt B i f f0 k next _ mm air air g st hist pool fl [] mu hmu rfl
      hfl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    exact air_splitA hash h txt B i f f0 k next _ mm air lost g st hist pool fl pb mu hmu hpb
      hfl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pb, mu, hmu, hpb,
      hfl => by
    simp only [accG, virtB]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)
      (fun rest => air_splitA hash h txt B i f f0 k next _ mm air lost g st hist rest fl pb
        mu hmu hpb hfl)

/-- The sum of the counts `virtB` over all values of the string `x` is at most the number of all
variants multiplied by `B`: on each path the first late answer to attempt `i` matches at most
one value. Holds for any read routes and packets of the attempt. -/
theorem virtB_sum (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat)
    (tp : Tape Bool (m+1)) (pk : Tape (BitVec (((d + v) + c) + (w + w))) (m+1)) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      mass (words c) (fun x =>
          virtB hash h txt B i x tp pk k s mm air lost g st hist P pool fl) ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => by
    simp only [virtB]
    rw [Late.mass_zero]
    exact Nat.zero_le _
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    rw [Late.mass_feed]
    refine feed_le _ _ _ _ (fun y => ?_)
      (virtB_sum hash h txt B i tp pk k (next (0, 0)) s mm air lost g st hist pool fl)
    rw [Late.mass_ite]
    split
    · exact virtB_sum hash h txt B i tp pk k (next (0, 0)) s mm air lost g st hist pool fl
    · exact virtB_sum hash h txt B i tp pk k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_sum hash h txt B i tp pk k _ s mm air lost g _ _ pool fl
  | _, _, _, .start (e := e) j taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    rw [Late.mass_ite]
    split
    · rw [Late.mass_feed]
      refine feed_le _ _ _ _ (fun a => ?_) (by rw [Late.mass_zero]; exact Nat.zero_le _)
      refine Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) ?_
      refine Nat.le_trans (mass_mono _ (fun P =>
        Nat.le_trans (Nat.le_of_eq (mass_swap _ _ _)) (mass_mono _ (fun sm =>
          virtB_sum hash h txt B i tp pk k _ s mm (j :: air) lost g st hist _ _)))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact virtB_sum hash h txt B i tp pk k refused s mm air lost g st hist pool fl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [virtB]
    rw [Late.mass_ite]
    split
    · rw [Late.mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_) (by rw [Late.mass_zero]; exact Nat.zero_le _)
      rw [Late.mass_ite]
      split
      · rw [Late.mass_ite]
        split
        · exact hit_sum hash h txt B i k _ _ _ _ _ _ _ hist _ _
        · rw [Late.mass_zero]
          exact Nat.zero_le _
      · exact virtB_sum hash h txt B i tp pk k _ _ _ _ _ _ _ hist _ _
    · exact virtB_sum hash h txt B i tp pk k absent s mm air lost g st hist pool fl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    rw [Late.mass_ite]
    split
    · rw [Late.mass_feed]
      refine feed_le _ _ _ _ (fun f => ?_)
        (virtB_sum hash h txt B i tp pk k next s mm air (j :: lost) g st hist pool fl)
      refine Nat.le_trans (mass_mono _ (fun x => ?_))
        (virtB_sum hash h txt B i tp pk k next s mm air (j :: lost) g st hist pool fl)
      split
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      · split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    · exact virtB_sum hash h txt B i tp pk k next s mm air lost g st hist pool fl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    rw [Late.mass_feed]
    exact feed_le _ _ _ _
      (fun ok => virtB_sum hash h txt B i tp pk k _ _ mm air lost _ st hist pool fl)
      (virtB_sum hash h txt B i tp pk k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_sum hash h txt B i tp pk k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_sum hash h txt B i tp pk k next _ mm air lost g st hist pool fl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    rw [Late.mass_solo]
    exact trySolo_le _ _ _ _ _ _ _ _ (by rw [Late.mass_zero]; exact Nat.zero_le _)
      (fun rest => virtB_sum hash h txt B i tp pk k next _ mm air lost g st hist rest fl)


/-! ## Shift of a replaced packet: Alice's string and the key assembled by Bob -/

theorem feed_scale_le {α : Type} (M : Nat) (o : Option α) (f g : α → Nat) (a b : Nat)
    (hf : ∀ y, M * f y ≤ g y) (ha : M * a ≤ b) : M * feed o f a ≤ feed o g b := by
  cases o with
  | none => exact ha
  | some y => exact hf y

theorem solo_scale_le {g w : Nat} (M a b : Nat) (f f1 : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : M * a ≤ b)
    (hc : ∀ rs, M * f rs ≤ f1 rs) :
    M * trySolo a f hf key tg ob rest ≤ trySolo b f1 hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some bb =>
    show M * (if tag hf bb key = tg then a else f rest) ≤
      (if tag hf bb key = tg then b else f1 rest)
    split
    · exact ha
    · exact hc rest

theorem avg_zero {Ω : Type} (ωs : List Ω) :
    2^c * mass ωs (fun _ => 0) ≤ mass ωs (fun _ => mass (words c) (fun _ => 0)) := by
  rw [Late.mass_zero, Nat.mul_zero]
  exact Nat.zero_le _

/-- An inequality of the form "`2^c` times a sum over variants is at most a sum over variants and
over all strings" passes through a sum over one more list. -/
theorem avg_mass {Ω Y : Type} (ωs : List Ω) (ys : List Y) (F : Y → Ω → Nat)
    (G : Y → Ω → BitVec c → Nat)
    (hFG : ∀ y, 2^c * mass ωs (F y) ≤ mass ωs (fun ω => mass (words c) (G y ω))) :
    2^c * mass ωs (fun ω => mass ys (fun y => F y ω)) ≤
      mass ωs (fun ω => mass (words c) (fun x => mass ys (fun y => G y ω x))) := by
  have l : mass ωs (fun ω => mass ys (fun y => F y ω)) = mass ys (fun y => mass ωs (F y)) :=
    mass_swap ωs ys (fun ω y => F y ω)
  have r : mass ωs (fun ω => mass (words c) (fun x => mass ys (fun y => G y ω x))) =
      mass ys (fun y => mass ωs (fun ω => mass (words c) (G y ω))) := by
    refine Eq.trans (mass_congr _ (fun ω => mass_swap (words c) ys (fun x y => G y ω x))) ?_
    exact mass_swap ωs ys (fun ω y => mass (words c) (fun x => G y ω x))
  rw [l, r, ← mass_scale_left]
  exact mass_mono _ hFG

theorem cancel_arith (D C E A R : Nat) (hD : 0 < D) (hE : 0 < E)
    (hh : D * C * E * A = E * (D * R)) : C * A ≤ R := by
  have h' : (D * E) * (C * A) = (D * E) * R := by
    have l : (D * E) * (C * A) = D * C * E * A := by ac_rfl
    have r : E * (D * R) = (D * E) * R := by ac_rfl
    rw [l, hh, r]
  exact Nat.le_of_eq (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hD hE) h')

/-- The basis of the bound. Suppose a packet on an unread route is replaced. Then a quantity that
depends on the packets of the attempt only through the key assembled by Bob and through Alice's
confirmation string behaves, in a sum over variants, as if Alice's string were arbitrary: a
shift of the replaced packet changes Alice's string and does not change the key assembled by
Bob. The lemma says nothing about the tag shares and Bob's answer: the quantity `J` does not get
them. The list of variants `ωs` is arbitrary, closed under such a shift (`hΩ`). -/
theorem swap_avg {Ω : Type} (tp : Tape Bool (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1)) (hsw : swapped tp edits = true)
    (ωs : List Ω) (pk : Ω → Tape (BitVec (((d + v) + c) + (w + w))) (m+1))
    (hΩ : ∀ (y : BitVec (((d + v) + c) + (w + w)))
        (H : Tape (BitVec (((d + v) + c) + (w + w))) (m+1) → Nat),
      mass ωs (fun ω => H (bumpSw tp edits y (pk ω))) = mass ωs (fun ω => H (pk ω)))
    (J : BitVec (((d + v) + c) + (w + w)) → BitVec c → Nat) :
    2^c * mass ωs (fun ω => J (combine (deliver edits (pk ω)))
        (confOf (d := d) (v := v) (outOf (combine (pk ω))))) ≤
      mass ωs (fun ω => mass (words c) (fun x => J (combine (deliver edits (pk ω))) x)) := by
  have sh : ∀ y : BitVec (((d + v) + c) + (w + w)),
      mass ωs (fun ω => J (combine (deliver edits (pk ω)))
        (confOf (d := d) (v := v) (outOf (combine (pk ω) ^^^ y)))) =
      mass ωs (fun ω => J (combine (deliver edits (pk ω)))
        (confOf (d := d) (v := v) (outOf (combine (pk ω))))) := by
    intro y
    refine Eq.trans (mass_congr _ (fun ω => ?_))
      (hΩ y (fun Q => J (combine (deliver edits Q))
        (confOf (d := d) (v := v) (outOf (combine Q)))))
    show J (combine (deliver edits (pk ω)))
        (confOf (d := d) (v := v) (outOf (combine (pk ω) ^^^ y))) =
      J (combine (deliver edits (bumpSw tp edits y (pk ω))))
        (confOf (d := d) (v := v) (outOf (combine (bumpSw tp edits y (pk ω)))))
    rw [deliver_bumpSw, combine_bumpSw tp edits y (pk ω) hsw]
  have c1 : 2^(((d + v) + c) + (w + w)) * mass ωs (fun ω => J (combine (deliver edits (pk ω)))
        (confOf (d := d) (v := v) (outOf (combine (pk ω))))) =
      mass (words (((d + v) + c) + (w + w))) (fun y =>
        mass ωs (fun ω => J (combine (deliver edits (pk ω)))
          (confOf (d := d) (v := v) (outOf (combine (pk ω) ^^^ y))))) := by
    rw [mass_congr _ sh, mass_const, WC.words_length]
  have c2 : mass (words (((d + v) + c) + (w + w))) (fun y =>
        mass ωs (fun ω => J (combine (deliver edits (pk ω)))
          (confOf (d := d) (v := v) (outOf (combine (pk ω) ^^^ y))))) =
      2^(w + w) * (2^(d + v) * mass ωs (fun ω =>
        mass (words c) (fun x => J (combine (deliver edits (pk ω))) x))) := by
    rw [mass_swap, ← mass_scale_left, ← mass_scale_left]
    apply mass_congr
    intro ω
    rw [xor_mass (combine (pk ω)) (fun t => J (combine (deliver edits (pk ω)))
      (confOf (d := d) (v := v) (outOf t)))]
    exact mass_conf (fun x => J (combine (deliver edits (pk ω))) x)
  have hL : 2^(((d + v) + c) + (w + w)) = 2^(d + v) * 2^c * 2^(w + w) := by
    rw [Nat.pow_add, Nat.pow_add]
  rw [c2, hL] at c1
  exact cancel_arith (2^(d + v)) (2^c) (2^(w + w)) _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) c1

/-- The count `virtB` into which the attempt's own confirmation string is substituted, in a sum
over the variants of its packets and with the factor `2^c`, is at most the sum of the counts over
all strings. The list of variants is closed under a shift of a replaced unread packet (`hΩ`);
such is the list of all values of the unread packets for given read ones. -/
theorem virtB_avg (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (i : Nat)
    (tp : Tape Bool (m+1)) (k : K) {Ω : Type} (ωs : List Ω)
    (pk : Ω → Tape (BitVec (((d + v) + c) + (w + w))) (m+1))
    (hΩ : ∀ (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
        (y : BitVec (((d + v) + c) + (w + w)))
        (H : Tape (BitVec (((d + v) + c) + (w + w))) (m+1) → Nat),
      mass ωs (fun ω => H (bumpSw tp edits y (pk ω))) = mass ωs (fun ω => H (pk ω))) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      2^c * mass ωs (fun ω => virtB hash h txt B i
          (confOf (d := d) (v := v) (outOf (combine (pk ω)))) tp (pk ω) k s mm air lost g st hist
          P pool fl) ≤
        mass ωs (fun ω => mass (words c) (fun x =>
          virtB hash h txt B i x tp (pk ω) k s mm air lost g st hist P pool fl))
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => by
    simp only [virtB]
    exact avg_zero ωs
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB, Late.mass_feed, Late.mass_ite]
    refine feed_scale_le _ _ _ _ _ _ (fun y => ?_)
      (virtB_avg hash h txt B i tp k ωs pk hΩ (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact virtB_avg hash h txt B i tp k ωs pk hΩ (next (0, 0)) s mm air lost g st hist pool fl
    · exact virtB_avg hash h txt B i tp k ωs pk hΩ _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_avg hash h txt B i tp k ωs pk hΩ _ s mm air lost g _ _ pool fl
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB, Late.mass_feed, Late.mass_ite]
    split
    · refine feed_scale_le _ _ _ _ _ _ (fun a => ?_) (avg_zero ωs)
      refine avg_mass ωs _ _ _ (fun P => ?_)
      refine avg_mass ωs _ _ _ (fun sm => ?_)
      exact virtB_avg hash h txt B i tp k ωs pk hΩ _ s mm (j :: air) lost g st hist _ _
    · exact virtB_avg hash h txt B i tp k ωs pk hΩ refused s mm air lost g st hist pool fl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [virtB, Late.mass_feed, Late.mass_ite]
    split
    · refine feed_scale_le _ _ _ _ _ _ (fun f => ?_) (avg_zero ωs)
      split
      · cases hsw : swapped tp edits with
        | false =>
          simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact avg_zero ωs
        | true =>
          refine Nat.le_trans (swap_avg tp edits hsw ωs pk (hΩ edits)
            (fun X x =>
              if (!lost.contains j && true &&
                  (echo true (some (confOf (d := d) (v := v) (outOf X)))).isNone) = true then
                hitL hash h txt B i x k (step s (.attempt j true)) ((j, none) :: mm)
                  (without j air) (without j lost) (g.tried s j true)
                  (vGrow st false true 0 (chunkOf (outOf X))
                    (some (confOf (d := d) (v := v) (outOf X))))
                  hist (next true (some (confOf (d := d) (v := v) (outOf X))))
                  (grown (Resume.upd (fun cl : MCell w => (takeFly cl).2) j pool) false true
                    (0 : BitVec (((d + v) + c) + (w + w))) X)
                  (Defer.upd fl j none)
              else 0))
            (Nat.le_of_eq (mass_congr _ (fun ω => Late.mass_ite _ _ _ _)))
      · exact virtB_avg hash h txt B i tp k ωs pk hΩ _ _ _ _ _ _ _ hist _ _
    · exact virtB_avg hash h txt B i tp k ωs pk hΩ absent s mm air lost g st hist pool fl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB, Late.mass_feed, Late.mass_ite]
    split
    · refine feed_scale_le _ _ _ _ _ _ (fun f => ?_)
        (virtB_avg hash h txt B i tp k ωs pk hΩ next s mm air (j :: lost) g st hist pool fl)
      split
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        exact virtB_avg hash h txt B i tp k ωs pk hΩ next s mm air (j :: lost) g st hist pool fl
      · split
        · exact avg_zero ωs
        · exact virtB_avg hash h txt B i tp k ωs pk hΩ next s mm air (j :: lost) g st hist pool
            fl
    · exact virtB_avg hash h txt B i tp k ωs pk hΩ next s mm air lost g st hist pool fl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB, Late.mass_feed]
    exact feed_scale_le _ _ _ _ _ _
      (fun ok => virtB_avg hash h txt B i tp k ωs pk hΩ _ _ mm air lost _ st hist pool fl)
      (virtB_avg hash h txt B i tp k ωs pk hΩ (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_avg hash h txt B i tp k ωs pk hΩ next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB]
    exact virtB_avg hash h txt B i tp k ωs pk hΩ next _ mm air lost g st hist pool fl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [virtB, Late.mass_solo]
    exact solo_scale_le _ _ _ _ _ _ _ _ _ _ (avg_zero ωs)
      (fun rest => virtB_avg hash h txt B i tp k ωs pk hΩ next _ mm air lost g st hist rest fl)


/-- The list of all shifts of unread packets is closed under a shift of a replaced unread
packet. -/
theorem shift_closed {L : Nat} {n : Nat} (taps : Tape Bool n) (P0 : Tape (BitVec L) n)
    (edits : Tape (Edit L) n) (y : BitVec L) (H : Tape (BitVec L) n → Nat) :
    mass (tapes (words L) n) (fun δs => H (bumpSw taps edits y (shiftT taps δs P0))) =
      mass (tapes (words L) n) (fun δs => H (shiftT taps δs P0)) := by
  refine Eq.trans (mass_congr _ (fun δs => ?_))
    (mass_bumpSw taps edits y (fun δs => H (shiftT taps δs P0)))
  rw [shiftT_bumpSw]

/-- The count of a send step for a quantity that depends on the randomness of the attempt through
what was read in flight, through the packets themselves, and through Alice's confirmation
string. Conditions: for every read set and packets, the sum of the quantity over all values of
the string is at most `Bnd` (`hsum`); on the list of all shifts of unread packets, substituting
the attempt's own string with the factor `2^c` gives at most the sum over all strings (`havg`;
for `virtB` this is `virtB_avg`). Then the sum over all the randomness of the attempt, multiplied
by `2^c`, is at most the number of variants of the attempt multiplied by `Bnd`. From the tag
shares the quantity gets only the ones read; they do not depend on the tag itself
(`Late.tags_avg`). At least one unread route is needed. -/
theorem start_avgA (taps : Tape Bool (m+1)) (open_ : tapped taps ≤ m)
    (tg : BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (Ψ : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1) →
      Tape (Option (BitVec w)) (m+1) → Tape (BitVec (((d + v) + c) + (w + w))) (m+1) →
      BitVec c → Nat) (Bnd : Nat)
    (hsum : ∀ o1 o2 Q, mass (words c) (fun x => Ψ o1 o2 Q x) ≤ Bnd)
    (havg : ∀ o1 o2 P0,
      2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun δs =>
          Ψ o1 o2 (shiftT taps δs P0)
            (confOf (d := d) (v := v) (outOf (combine (shiftT taps δs P0))))) ≤
        mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun δs =>
          mass (words c) (fun x => Ψ o1 o2 (shiftT taps δs P0) x))) :
    2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Ψ (observe taps P) (observe taps (split (tg (combine P)) sm)) P
            (confOf (d := d) (v := v) (outOf (combine P))))) ≤
      veilSize (((d + v) + c) + (w + w)) w m * Bnd := by
  have lt : tapped taps < m + 1 := Nat.lt_succ_of_le open_
  have hN : 0 < (2^(((d + v) + c) + (w + w)))^(m+1) := by
    rw [← Nat.pow_mul]
    exact Nat.two_pow_pos _
  -- for given tag shares read: shifts of unread packets
  have orb : ∀ o2 : Tape (Option (BitVec w)) (m+1),
      2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P)))) ≤
        (2^(((d + v) + c) + (w + w)))^(m+1) * Bnd := by
    intro o2
    have s1 : ∀ δs : Tape (BitVec (((d + v) + c) + (w + w))) (m+1),
        mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          Ψ (observe taps P) o2 (shiftT taps δs P)
            (confOf (d := d) (v := v) (outOf (combine (shiftT taps δs P))))) =
        mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P)))) := by
      intro δs
      refine Eq.trans (mass_congr _ (fun P => ?_))
        (mass_shiftT taps δs (fun Q =>
          Ψ (observe taps Q) o2 Q (confOf (d := d) (v := v) (outOf (combine Q)))))
      show Ψ (observe taps P) o2 (shiftT taps δs P) _ =
        Ψ (observe taps (shiftT taps δs P)) o2 (shiftT taps δs P) _
      rw [observe_shiftT]
    have e1 : mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun δs =>
            Ψ (observe taps P) o2 (shiftT taps δs P)
              (confOf (d := d) (v := v) (outOf (combine (shiftT taps δs P)))))) =
        (2^(((d + v) + c) + (w + w)))^(m+1) *
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P)))) := by
      rw [mass_swap, mass_congr _ s1, mass_const, WC.tapes_length, WC.words_length]
    have key : (2^(((d + v) + c) + (w + w)))^(m+1) *
        (2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P))))) ≤
        (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^(((d + v) + c) + (w + w)))^(m+1) * Bnd) := by
      have e2 : (2^(((d + v) + c) + (w + w)))^(m+1) *
          (2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P))))) =
          2^c * ((2^(((d + v) + c) + (w + w)))^(m+1) *
            mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
              Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P))))) := by
        ac_rfl
      rw [e2, ← e1, ← mass_scale_left]
      refine Nat.le_trans (mass_mono _ (fun P => Nat.le_trans (havg (observe taps P) o2 P)
        (mass_mono _ (fun δs => hsum _ _ _)))) (Nat.le_of_eq ?_)
      rw [mass_const, mass_const, WC.tapes_length, WC.words_length]
    exact Nat.le_of_mul_le_mul_left key hN
  -- tag shares
  have sA : 2^w * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Ψ (observe taps P) (observe taps (split (tg (combine P)) sm)) P
            (confOf (d := d) (v := v) (outOf (combine P))))) =
      mass (tapes (words w) (m+1)) (fun τ =>
        mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          Ψ (observe taps P) (observe taps τ) P
            (confOf (d := d) (v := v) (outOf (combine P))))) := by
    rw [← mass_scale_left]
    refine Eq.trans (mass_congr _ (fun P => tags_avg taps lt (tg (combine P))
      (fun o2 => Ψ (observe taps P) o2 P (confOf (d := d) (v := v) (outOf (combine P)))))) ?_
    exact mass_swap _ _ _
  have tot : 2^w * (2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          Ψ (observe taps P) (observe taps (split (tg (combine P)) sm)) P
            (confOf (d := d) (v := v) (outOf (combine P)))))) ≤
      2^w * ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m * Bnd) := by
    have e : 2^w * (2^c * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          mass (tapes (words w) m) (fun sm =>
            Ψ (observe taps P) (observe taps (split (tg (combine P)) sm)) P
              (confOf (d := d) (v := v) (outOf (combine P)))))) =
        2^c * (2^w * mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
          mass (tapes (words w) m) (fun sm =>
            Ψ (observe taps P) (observe taps (split (tg (combine P)) sm)) P
              (confOf (d := d) (v := v) (outOf (combine P)))))) := by
      ac_rfl
    rw [e, sA, ← mass_scale_left]
    refine Nat.le_trans (mass_mono _ (fun τ => orb (observe taps τ))) (Nat.le_of_eq ?_)
    rw [mass_const, WC.tapes_length, WC.words_length, Nat.pow_succ]
    ac_rfl
  exact Nat.le_of_mul_le_mul_left tot (Nat.two_pow_pos w)


/-! ## Bound on the count of matched late answers after acceptance -/

/-- Bound on the count of matched late answers after accepted attempts. From a state without
entries of the list `pb`, in which the entry is forbidden for each attempt in flight, the count,
multiplied by `2^c`, is at most `(pot + 3r) · B` per variant of sends: `pot` is the number of
places of Alice's masks without an attempt in flight, `r` is a bound on the number of deliveries
of attempts and of adversary's own sendings. Holds for every hash key and every mask reserve:
the bound does not depend on the tag hash. The condition on the strategy is as in the secrecy
theorems: in each send at most `m` channels out of `m + 1` are read. -/
theorem acc_main (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), P.Incomplete →
      ∀ (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
        (hist : List (BitVec d)) (pool : List (MCell w))
        (fl : VFlights (((d + v) + c) + (w + w)) w m) (mu : List Nat),
      (∀ i, air.contains i = true → mu.contains i = true) →
      2^c * accG hash h txt B k s mm air lost g st hist P pool fl [] mu ≤
        (pot s air + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => by
    show 2^c * 0 ≤ _
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | _, _, _, .send n j next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    refine mul_feed_le _ _ _ _ _ (fun y => ?_)
      (acc_main hash h txt B k (next (0, 0)) (inc _) s mm air lost g st hist pool fl mu hc)
    split
    · exact acc_main hash h txt B k (next (0, 0)) (inc _) s mm air lost g st hist pool fl
        mu hc
    · exact acc_main hash h txt B k _ (inc _) s mm air lost g _ hist pool fl mu hc
  | _, _, _, .deliver n p next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    exact acc_main hash h txt B k _ (inc _) s mm air lost g _ _ pool fl mu hc
  | _, _, _, .start (e := e) (r := r) j taps next refused, inc, s, mm, air, lost, g, st, hist,
      pool, fl, mu, hc => by
    simp only [accG]
    split
    · rename_i hstart
      have hp := pot_start s air j hstart
      refine mul_feed_le _ _ _ _ _ (fun a => ?_) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
      have step1 : mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              accG hash h txt B k s mm (j :: air) lost g st hist
                (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
                (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
                (without j mu))) ≤
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              accG hash h txt B k s mm (j :: air) lost g st hist
                (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
                (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
                (j :: without j mu))) +
          mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
            mass (tapes (words w) m) (fun sm =>
              (fun o1 o2 Q x => virtB hash h txt B j x taps Q k s mm (j :: air) lost g st
                hist (next o1 o2) (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
                (Defer.upd fl j (some (flight0 _ w m))))
                (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)) P
                (confOf (d := d) (v := v) (outOf (combine P))))) := by
        refine mass_le_add _ _ _ _ (fun P => mass_le_add _ _ _ _ (fun sm => ?_))
        have as := air_splitA hash h txt B j ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩
          (flight0 _ w m) k
          (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
          s mm (j :: air) lost g st hist (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
          (without j mu) (without_self j mu) rfl (Defer.upd_same _ _ _)
        rw [Defer.upd_idem] at as
        exact as
      have b1 := mass2_le (tapes (words (((d + v) + c) + (w + w))) (m+1)) (tapes (words w) m)
        (fun P sm => accG hash h txt B k s mm (j :: air) lost g st hist
          (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
          (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) []
          (j :: without j mu)) (2^c)
        ((pot s (j :: air) + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e))
        (fun P sm => acc_main hash h txt B k _ (inc.2.1 _ _) s mm (j :: air) lost g st hist
          _ _ _ (clean_start air mu j hc))
      have b2 := start_avgA taps inc.1 (fun κ => tag (hash k) a κ)
        (fun o1 o2 Q x => virtB hash h txt B j x taps Q k s mm (j :: air) lost g st hist
          (next o1 o2) (Resume.upd (fun cl : MCell w => (takeA cl).2) j pool)
          (Defer.upd fl j (some (flight0 _ w m))))
        (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
        (fun o1 o2 Q => virtB_sum hash h txt B j taps Q k (next o1 o2) s mm (j :: air) lost
          g st hist _ _)
        (fun o1 o2 P0 => virtB_avg hash h txt B j taps k
          (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun δs => shiftT taps δs P0)
          (fun edits y H => shift_closed taps P0 edits y H) (next o1 o2) s mm (j :: air)
          lost g st hist _ _)
      rw [WC.tapes_length, WC.tapes_length, WC.words_length, WC.words_length] at b1
      refine Nat.le_trans (Nat.mul_le_mul_left _ step1) ?_
      rw [Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add b1 b2) ?_
      exact start_arith _ _ _ _ r B e hp.1
    · exact acc_main hash h txt B k refused inc.2.2 s mm air lost g st hist pool fl mu hc
  | _, _, _, .land (r := r) j edits tagEdits echo next absent, inc, s, mm, air, lost, g, st,
      hist, pool, fl, mu, hc => by
    simp only [accG]
    split
    · rename_i hin
      refine mul_feed_le _ _ _ _ _ (fun f => ?_) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
      rw [hc j (inAir_air s air j hin), pbLand_muted]
      refine Nat.le_trans (acc_main hash h txt B k _ (inc.1 _ _) _ _ _ _ _ _ hist _ _ _
        (clean_land air mu j hc)) ?_
      refine Nat.mul_le_mul_right _ ?_
      have pl := pot_land s air j (vAcc hash k (look (none, none) j pool).2 f edits tagEdits)
      omega
    · exact acc_main hash h txt B k absent inc.2 s mm air lost g st hist pool fl mu hc
  | _, _, _, .early j z next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    split
    · refine mul_feed_le _ _ _ _ _ (fun f => ?_)
        (acc_main hash h txt B k next inc s mm air (j :: lost) g st hist pool fl mu hc)
      split
      · show 2^c * 0 ≤ _
        rw [Nat.mul_zero]
        exact Nat.zero_le _
      · exact acc_main hash h txt B k next inc s mm air (j :: lost) g st hist pool fl mu hc
    · exact acc_main hash h txt B k next inc s mm air lost g st hist pool fl mu hc
  | _, _, _, .confirm j next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    refine mul_feed_le _ _ _ _ _ (fun ok => ?_)
      (acc_main hash h txt B k (next false) (inc _) s mm air lost g st hist pool fl mu hc)
    refine Nat.le_trans (acc_main hash h txt B k _ (inc _) _ mm air lost _ st hist pool fl
      mu hc) ?_
    rw [pot_confirm]
    exact Nat.le_refl _
  | _, _, _, .restartA next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    refine Nat.le_trans (acc_main hash h txt B k next inc _ mm air air g st hist pool fl mu
      hc) ?_
    rw [pot_restartA]
    exact Nat.le_refl _
  | _, _, _, .restartB next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu, hc => by
    simp only [accG]
    exact acc_main hash h txt B k next inc _ mm air lost g st hist pool fl mu hc
  | _, _, _, .solo (r := r) j key tg next, inc, s, mm, air, lost, g, st, hist, pool, fl, mu,
      hc => by
    simp only [accG]
    refine mul_solo_le _ _ _ _ _ _ _ _ _
      (by show 2^c * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _) (fun rest => ?_)
    refine Nat.le_trans (acc_main hash h txt B k next inc _ mm air lost g st hist rest fl mu
      hc) ?_
    refine Nat.mul_le_mul_right _ ?_
    show pot s air + 3 * r ≤ pot s air + 3 * (r + 1)
    omega


/-- The count of the game `veilA` is at most the number of all variants multiplied by `B`, if
each payoff is at most `B` per variant of the remaining sends. -/
theorem veilA_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : ∀ e s air lost g st hist,
      Lf e s air lost g st hist ≤ B * (veilSize (((d + v) + c) + (w + w)) w m)^e)
    (hC : Bounded B Cf) (hM : Bounded B Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilA hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb ≤
        B * (veilSize (((d + v) + c) + (w + w)) w m)^e
  | _, _, _, .done, s, _, air, lost, g, st, hist, _, _, _, _, _ => hL _ s air lost g st hist
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    refine feed_le _ _ _ _ (fun x => ?_)
      (veilA_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist pool fl
        pa mu pb)
    split
    · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st hist
        pool fl pa mu pb
    · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ hist pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    exact veilA_le hash h txt B Lf Cf Mf hL hC hM k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start (e := e) i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa,
      mu, pb => by
    simp only [veilA]
    split
    · refine feed_le _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine Nat.le_trans (mass_mono _ (fun P => mass_mono _ (fun sm =>
        veilA_le hash h txt B Lf Cf Mf hL hC hM k _ s mm (i :: air) lost g st hist _ _ pa
          _ pb))) ?_
      rw [mass_const, mass_const, WC.tapes_length, WC.tapes_length, WC.words_length,
        WC.words_length]
      show (2^(((d + v) + c) + (w + w)))^(m+1) * ((2^w)^m *
          (B * (veilSize (((d + v) + c) + (w + w)) w m)^e)) ≤
        B * ((veilSize (((d + v) + c) + (w + w)) w m)^e *
          ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^m))
      exact Nat.le_of_eq (by ac_rfl)
    · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k refused s mm air lost g st hist pool fl
        pa mu pb
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb => by
    simp only [veilA]
    split
    · refine feed_le _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilA_le hash h txt B Lf Cf Mf hL hC hM k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k absent s mm air lost g st hist pool fl
        pa mu pb
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    split
    · refine feed_le _ _ _ _ (fun f => ?_)
        (veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist pool fl
          pa mu pb)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st hist
          pool fl pa mu pb
    · refine feed_le _ _ _ _ (fun y => ?_) ?_
      · split
        · exact hM _ _ _ (.early i z) k s mm air lost g st hist next pool fl
        · refine feed_le _ _ _ _ (fun x => ?_)
            (veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl pa
              mu _)
          split
          · exact hM _ _ _ (.early i z) k s mm air lost g st hist next pool fl
          · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool
              fl _ mu _
      · refine feed_le _ _ _ _ (fun x => ?_)
          (veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl pa mu
            pb)
        split
        · exact hM _ _ _ (.early i z) k s mm air lost g st hist next pool fl
        · exact veilA_le hash h txt B Lf Cf Mf hL hC hM k next s mm air lost g st hist pool fl
            _ mu pb
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    exact feed_le _ _ _ _
      (fun ok => veilA_le hash h txt B Lf Cf Mf hL hC hM k _ _ mm air lost _ st hist pool fl
        pa mu pb)
      (veilA_le hash h txt B Lf Cf Mf hL hC hM k (next false) s mm air lost g st hist pool fl
        pa mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    exact veilA_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air air g st hist pool fl [] mu
      []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    exact veilA_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist pool fl pa mu
      pb
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilA]
    exact trySolo_le _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilA_le hash h txt B Lf Cf Mf hL hC hM k next _ mm air lost g st hist rest
        fl pa mu pb)

/-- The count of matched late answers after accepted attempts in the game from the start: with
`p` shared masks by the ledger, and no attempts in flight and no waits. Multiplied by `2^c`, it
is at most `(p + 3r) · B` per variant of sends — for every hash key and every mask reserve of
the game. As a fraction of the number of variants of sends `veilSize^e`: at most
`(p + 3r) / 2^c`. Condition: the strategy reads at most `m` channels in each send. -/
theorem acc_hit_init (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d)) (B : Nat)
    (k : K) (p : Nat) {e r q : Nat} (P : VPlan d v w c m e r q) (inc : P.Incomplete)
    (pool : List (MCell w)) :
    2^c * accG hash h txt B k (init p) [] [] [] Watch.start State.start [] P pool
        (fun _ => none) [] [] ≤
      (p + 3 * r) * (B * (veilSize (((d + v) + c) + (w + w)) w m)^e) := by
  have hm := acc_main hash h txt B k P inc (init p) [] [] [] Watch.start State.start [] pool
    (fun _ => none) [] (fun i hi => absurd hi (fun hh => nomatch hh))
  rw [pot_init] at hm
  exact hm

/-- The game with a late answer, also after an accepted attempt, from the start: `p` shared
masks, no attempts in flight and no waits. -/
def accGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilA hash h txt Lf Cf Mf k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none) [] [] []

/-- If on no unread route a packet is replaced, Alice's confirmation string equals the string
assembled from the packets that reached Bob, with a correction computed from what was read in
flight and from the edits. If Bob accepted the attempt, the string assembled from the packets
that arrived is his confirmation string. This is a corollary of `known_key` for parts of the
key; it does not touch Bob's answer or the hash. -/
theorem known_conf (taps : Tape Bool (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (P : Tape (BitVec (((d + v) + c) + (w + w))) (m+1)) (hs : swapped taps edits = false) :
    confOf (d := d) (v := v) (outOf (combine P)) =
      confOf (d := d) (v := v) (outOf (combine (deliver edits P))) ^^^
        confOf (d := d) (v := v) (outOf (drift (observe taps P) edits)) := by
  rw [known_key taps edits P hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [confOf, padOf, outOf, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  cases (combine P).getLsbD (w + w + i) <;>
    cases (drift (observe taps P) edits).getLsbD (w + w + i) <;> simp


end Game

/-! ## Transfer of the bounds to the game with a late answer after acceptance -/

section Top

variable {s w m : Nat}

/-- Transfer of the comparison of two worlds. Suppose that for a pair of games `Late.lateGame`
(a late answer only after a rejection) with block choice rules `txt0`, `txt1` and payoffs `L`,
`C`, `D` — each world's own — a bound `β` holds. Then for the pair of games `accGame` (a late
answer also after acceptance) with the same strategy, rules and payoffs the bound
`β + 2 · (p + 3r)` holds, in units of `1 / 2^(w+1)`: here `c = w + 1`. Conditions: the strategy
reads at most `m` channels in each send; all payoffs are at most `N` per variant of the
remaining sends. The block choice rule is arbitrary: a stream, a device, a device that composes
the blocks itself. The round tag hash and the data tag hash are arbitrary. -/
theorem acc_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hL1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC0 : ∀ kd, Bounded N (C0 kd)) (hC1 : ∀ kd, Bounded N (C1 kd))
    (hD0 : ∀ kd, Bounded N (D0 kd)) (hD1 : ∀ kd, Bounded N (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool => lateGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => lateGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecTilt s w p
      (fun kd k pool => accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + 2 * (p + 3 * r)) :=
  tilt_near p _ _ _ _
    (fun kd k pool => accG hash (dh kd) txt0 N k (init p) [] [] [] Watch.start State.start []
      P pool (fun _ => none) [] [])
    (fun kd k pool => accG hash (dh kd) txt1 N k (init p) [] [] [] Watch.start State.start []
      P pool (fun _ => none) [] [])
    _ β (p + 3 * r) ht
    (fun kd k pool => acc_upper hash (dh kd) txt0 N (L0 kd) (C0 kd) (D0 kd) (hD0 kd) k P
      (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] [] [])
    (fun kd k pool => acc_lower hash (dh kd) txt1 N (L1 kd) (C1 kd) (D1 kd) (hL1 kd) (hC1 kd)
      (hD1 kd) k P (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] [] [])
    (fun kd k pool => acc_hit_init hash (dh kd) txt0 N k p P inc pool)
    (fun kd k pool => acc_hit_init hash (dh kd) txt1 N k p P inc pool)
    (fun kd k _ => veilA_le hash (dh kd) txt0 N (L0 kd) (C0 kd) (D0 kd) (hL0 kd) (hC0 kd)
      (hD0 kd) k P _ _ _ _ _ _ _ _ _ _ _ _)
    (fun kd k _ => veilA_le hash (dh kd) txt1 N (L1 kd) (C1 kd) (D1 kd) (hL1 kd) (hC1 kd)
      (hD1 kd) k P _ _ _ _ _ _ _ _ _ _ _ _)

/-- Transfer of an upper bound: if for the game `Late.lateGame` a bound `β` holds, then for the
game `accGame` with the same strategy, block choice rule and payoffs the bound `β + (p + 3r)`
holds. The conditions are as in `acc_tilt`. The count of matched late answers after accepted
attempts is counted in full. -/
theorem acc_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hC : ∀ kd, Bounded N (C kd)) (hD : ∀ kd, Bounded N (D kd))
    (hb : SecBound s w p
      (fun kd k pool => lateGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecBound s w p
      (fun kd k pool => accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + (p + 3 * r)) :=
  bound_near p _ _
    (fun kd k pool => accG hash (dh kd) txt N k (init p) [] [] [] Watch.start State.start []
      P pool (fun _ => none) [] [])
    _ β (p + 3 * r) hb
    (fun kd k pool => acc_upper hash (dh kd) txt N (L kd) (C kd) (D kd) (hD kd) k P
      (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) [] [] [])
    (fun kd k pool => acc_hit_init hash (dh kd) txt N k p P inc pool)
    (fun kd k _ => veilA_le hash (dh kd) txt N (L kd) (C kd) (D kd) (hL kd) (hC kd) (hD kd)
      k P _ _ _ _ _ _ _ _ _ _ _ _)

/-- The last session with a late answer, also after acceptance: comparison of two worlds. The
game is `Carry.carryGame` with a late answer; after a matched late answer the payoffs `D0`, `D1`
are arbitrary bounded ones. The bound is `19r + 3q + 4 · (p + 3r)`: to the bound of
`Rollover.carry_sec` are added the fractions of matched late answers after a rejection and after
an acceptance, in each world. The conditions are as in `carry_sec`. -/
theorem acc_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) := by
  have fin := acc_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p P inc
    (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1 M
    (19 * r + 3 * q + 2 * (p + 3 * r))
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _))
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left M (verdict_le _ _)) b0 b1 d0 d1
    (late_carry_sec codes0 codes1 same p P inc T M C0 C1 D0 D1 b0 b1 d0 d1)
  have e4 : 19 * r + 3 * q + 2 * (p + 3 * r) + 2 * (p + 3 * r) =
      19 * r + 3 * q + 4 * (p + 3 * r) := by omega
  rw [e4] at fin
  exact fin

/-- The last session with a late answer, also after acceptance: a bad outcome. The game is the
stopped game `ChainBad.badLast` with a late answer. What is counted is the same as in
`Late.late_last_bad`; a matched late answer after an accepted attempt by the same payoff `D`,
any one that is at most one per variant. The bound is `11r + 2q + 2 · (p + 3r)`. The condition
is as in `ChainBad.last_bad`. -/
theorem acc_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) :
    SecBound s w p
      (fun kd k pool => accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) := by
  have hb : SecBound s w p
      (fun kd k pool => lateGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      (1 * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + (p + 3 * r)) := by
    rw [Nat.one_mul]
    exact late_last_bad codes p P inc D hD
  have fin := acc_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes) p P inc (fun _ => leafX 1 (onHist badSplit))
    (fun _ => stopX 1 (onHist badSplit)) D 1 (11 * r + 2 * q + (p + 3 * r))
    (fun _ _ _ _ _ _ _ _ => Nat.mul_le_mul_left 1 (verdict_le _ _))
    (fun _ e r q stop k s mm air lost g st hist next pool fl =>
      stopX_le 1 e (onHist badSplit) stop k s mm air lost g st hist next pool fl) hD hb
  have e2 : 11 * r + 2 * q + (p + 3 * r) + (p + 3 * r) = 11 * r + 2 * q + 2 * (p + 3 * r) := by
    omega
  rw [Nat.one_mul, e2] at fin
  exact fin

/-- The game of a device that composes the blocks itself, with a late answer also after
acceptance: `Late.lateMade`, in which the course is the game `accGame`. -/
def accMade (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => accGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) (L kd)
    (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
    (D kd) k p P pool

/-- A session in which the device composes the blocks: comparison of two worlds. Any bound `β`
for the pair of games `Late.lateMade` (for example, from `Late.late_made`) gives the bound
`β + 2 · (p + 3r)` for the pair of games `accMade` with the same strategy and payoffs.
Conditions: the strategy reads at most `m` channels in each send; the leaf payoffs and the
payoffs `D` are at most `N`, the payoffs `C` at most one. In the bound from `Late.late_made` the
term `2 · (p + 3r)` is already present, so the result contains `4 · (p + 3r)`. The hashes here
are `Toeplitz.hash`, as for `lateMade`. -/
theorem acc_made (codes0 codes1 : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (hL0 : ∀ kd e' sy air lost g st hist, L0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hL1 : ∀ kd e' sy air lost g st hist, L1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (ht : SecTilt s w p (lateMade codes0 p T NS L0 N C0 D0 P)
      (lateMade codes1 p T NS L1 N C1 D1 P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecTilt s w p (accMade codes0 p T NS L0 N C0 D0 P) (accMade codes1 p T NS L1 N C1 D1 P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + 2 * (p + 3 * r)) :=
  acc_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (Compose.madeText codes0 p T) (Compose.madeText codes1 p T) p P inc L0 L1
    (fun kd => afterMark (afters NS (codes0.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C0 kd))))
    (fun kd => afterMark (afters NS (codes1.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C1 kd)))) D0 D1 N β hL0 hL1
    (fun kd => chainCont_bounded N _ _ (C0 kd) (b0 kd))
    (fun kd => chainCont_bounded N _ _ (C1 kd) (b1 kd)) d0 d1 ht

/-- The same for an upper bound: a bound `β` for the game `Late.lateMade` (for example, from
`Late.late_made_bad`, where the term `p + 3r` is already present) gives the bound `β + (p + 3r)`
for the game `accMade`. The conditions are as in `acc_made`. -/
theorem acc_made_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N β : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
    (hL : ∀ kd e' sy air lost g st hist, L kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (b : ∀ kd i, Bounded 1 (C kd i)) (hD : ∀ kd, Bounded N (D kd))
    (hb : SecBound s w p (lateMade codes p T NS L N C D P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e) β) :
    SecBound s w p (accMade codes p T NS L N C D P)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (β + (p + 3 * r)) :=
  acc_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) p P inc L
    (fun kd => afterMark (afters NS (codes.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (C kd)))) D N β hL
    (fun kd => chainCont_bounded N _ _ (C kd) (b kd)) hD hb

end Top


/-! ## Checking the definitions on small parameters -/

section Small

/-- The channel in flight is not read, and the packet on it is replaced. Bob accepts the
attempt: with the constant hash of the example `acc_counts` the tag fits any key. At delivery
the adversary assigns Alice nothing, and then brings the string `z`. -/
def accRun (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 z .done) .done) .done

/-- The same course, but the packet is not replaced, only shifted. -/
def accShift (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 z .done) .done) .done

/-- The same course, but the channel is read. The condition of the theorems on read channels is
violated here. -/
def accSeen (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons true .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 z .done) .done) .done

/-- The same course as `accRun`, but at delivery the rule `echo` assigned Alice a string. -/
def accEcho (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => some 0)
      (fun _ _ => .early 0 z .done) .done) .done

/-- The same course as `accRun`, but the tag share is replaced as well: Bob rejects the
attempt. -/
def accRefused (z : BitVec 3) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.overwrite 1) .nil)
      (fun _ _ => none) (fun _ _ => .early 0 z .done) .done) .done

/-- The same course as `accRun`, but before delivery Alice was brought a string `y`: if it did
not match, Alice no longer waits for the attempt. -/
def accLost (y z : BitVec 3) : VPlan 0 0 1 3 0 1 1 2 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .early 0 y
      (.land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
        (fun _ _ => .early 0 z .done) .done)) .done

/-- The definitions are not empty, and there are examples on the boundaries of the rule. One
channel (`m = 0`), a confirmation string of three bits, a constant hash, one shared mask at the
start; there are 32 variants of sends.

* `accRun`: the channel is not read, the packet is replaced, Bob accepted. A late answer at
  random matches in 4 variants out of 32, that is `1 / 2^c`; the bound `(p + 3r) / 2^c = 4 / 8`
  holds.
* `accShift`: the packet is shifted. The game gives no late comparison, the count is 0; the
  adversary computes Alice's string at delivery (`known_conf`).
* `accSeen`: the channel is read (the condition on read channels is violated). The count is 0
  for the same reason.
* `accEcho`: the rule `echo` assigned a string at delivery. There is no late comparison, the
  count is 0.
* `accRefused`: Bob rejected. In the count after acceptance it is 0; the entry went into the
  list after rejection, and the count `Late.lateHit` equals 4.
* `accLost`: an early answer is brought before delivery. If it did not match, Alice does not
  wait for the attempt; if it matched, the count stops with zero. The count is 0.
* The game `veilA` with the payoff "everything" on the course `accRun` and on the course
  `Late.lateRun` (Bob's rejection) gives 4 variants each.
* The last line is the count `virtB` for an attempt in flight: the late answer `5` is compared
  with the passed string `x = 5`, not with the string of the packets `pk`; the count is 1 with
  one variant. -/
theorem acc_counts :
    accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accRun 5) [(some 0, some 0)] (fun _ => none) [] [] = 4 ∧
      accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accShift 5) [(some 0, some 0)] (fun _ => none) [] [] = 0 ∧
      accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accSeen 5) [(some 0, some 0)] (fun _ => none) [] [] = 0 ∧
      accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accEcho 5) [(some 0, some 0)] (fun _ => none) [] [] = 0 ∧
      accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accRefused 5) [(some 0, some 0)] (fun _ => none) [] [] = 0 ∧
      lateHit (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accRefused 5) [(some 0, some 0)] (fun _ => none) [] [] = 4 ∧
      accG (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 () (init 1) [] [] [] Watch.start State.start []
        (accLost 2 5) [(some 0, some 0)] (fun _ => none) [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] (accRun 5) [(some 0, some 0)] (fun _ => none) [] [] [] = 4 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] (lateRun 5) [(some 0, some 0)] (fun _ => none) [] [] [] = 4 ∧
      virtB (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) 1 0 5 (.cons false .nil) (.cons 9 .nil) () (init 1) []
        [0] [] Watch.start State.start []
        (.land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
          (fun _ _ => .early 0 5 (.done : VPlan 0 0 1 3 0 0 0 0)) .done)
        [(none, some 0)] (fun j => if j = 0 then some (flight0 _ 1 0) else none) = 1 := by
  decide

end Small

end LateAcc
end Retry
