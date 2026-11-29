import Routes
import Known
import Recall

set_option autoImplicit false

/-!
# The joint game: three adversary extensions in one play

Before this module the three adversary extensions were proved separately, each in its own game:

* memory of what was read in flight - `Recall.lean`, the games `Carry.veilG` and
  `Adaptive.veilT`;
* choice of the routes to read from what has already been read - `Routes.lean`, the game
  `Routes.veilQ` on top of `Adaptive.veilT`, without a late answer;
* a late answer to the sender - `Late.lean`, `LateAcc.lean`, `Settle.lean`, `Known.lean`,
  strategies with a set of routes to read named in advance.

An adversary that does all this in one session was not covered by any theorem. Here there is one
game.

## The game

`veilJ`. The strategies are `Routes.XPlan`: when an attempt is sent, the adversary reads the
routes one at a time and chooses the next one from what has already been read; the number of
reads is named in the sending step. The play is the game `Known.veilK`: a late answer is
compared with the sender's string, a late answer that does not match clears the wait, and the
sender's string, where the adversary knows it, need not be assigned on delivery. The memory is
the strategy `recordX N A`, which writes what was read into the log.

## What is proved

* `joint_exact` - the count of the joint game of a strategy `A` equals the count of the game
  `Known.veilK` of the ordinary strategy `tr A`, which reads the first routes in a row. The
  equality is exact, for every hash key and every supply of masks. The basis is `veilK_rearr`:
  the game does not distinguish the names of the routes if the marks of what was read, the
  packets, the tag shares and the edits are permuted together.
* `joint_game` - from the start, the count of the joint game equals the count of
  `LateAcc.accGame` of the strategy `echoFix noTab (tr A)`. Therefore the bounds of
  `LateAcc.lean` carry over with the same numbers: `joint_tilt`, `joint_bound`.
* The last session: `joint_carry_sec` (comparison of two worlds, `19r + 3q + 4 · (p + 3r)`),
  `joint_last_bad` (bad outcome, `11r + 2q + 2 · (p + 3r)`).
* A session with a rollover in which the blocks are composed by the device: `joint_made` and
  `joint_made_bad` - the bounds of `Late.late_made` and `Late.late_made_bad` with one more
  added term for the late answers after accepted attempts, `2 · (p + 3r)` and `p + 3r`. The next
  stage is any pair of games with bound `β`, as in `Late.late_made`.
* Memory: `recordX_admissible` - a strategy with recording satisfies all the conditions of these
  theorems on the strategy if the original one does, so the theorems apply to the strategy
  `recordX N A`;
  `recordX_free`, `joint_free` - recording changes only the log: for rules and payoffs that do
  not read the records, the count is the same if the bookkeeping number `N` is at least the
  bound `r` on deliveries; `seenCode_inj` - what was read is recovered from the code.
* The payoffs that the theorems themselves build do not read the sender's wait marks:
  `blind_allLeaf`, `blind_badLeaf`, `blind_splitLeaf`, `blind_heldRule`, `blind_rollLeaf` and
  the lemmas `Settle.blind_…`.
* `joint_counts`, `readAll_not_incomplete` - examples on three routes: what the joint game
  counts, how it differs from `Settle.veilF` and `LateAcc.veilA`, and an example of a strategy
  outside the condition on the number of reads. The boundaries of the condition `Routes.Flat`
  are in `Routes.probe_counts`, those of the condition `XTame` in `Known.known_edges` and
  `Settle.faith_counts`.

## Conditions of the theorems

Every condition is written in the statement. The equalities `joint_exact` and `joint_game` hold
for any number of reads; the numbers of the theorems about sessions require, in addition, the
conditions of the earlier theorems.

* `XPlan.Incomplete`: in every sending the strategy reads at most `m` routes out of `m + 1`. The
  type of strategies does not guarantee this; it is a condition of the theorems about sessions.
  Without it the theorems about sessions give no bound; an example of a strategy outside the
  condition is `readAll`.
* `XTame`: the strategy does not place a step `confirm i` after a step `early i`. The
  justification is narrower than the condition. The sender compares the first string that
  arrives, and there is no second one for the same attempt - this concerns a step `early i`
  after delivery. But the condition forbids a step `confirm i` also after a step `early i` that
  stands before the sending of attempt `i` or while it is in flight. In the most general game a
  step `confirm i` after a step `early i` made after the delivery of attempt `i` does not yield
  a key (an example is `Known.known_edges`; there is no theorem about this); the condition is
  needed for the passage to the game `LateAcc.veilA`, where it would yield a key.
* `Settle.BlindT`, `BlindL`, `BlindC`: the rule for choosing a block and the payoffs do not
  read the sender's wait marks. For the payoffs that the theorems build themselves these are
  lemmas; for payoffs given by parameters (`C`, `D`, and in `joint_made` also `A`, `B`) this is
  a condition. The condition `BlindL` is essential: an example is in `joint_counts`.
* `Routes.Flat`: the continuation after a stop and the payoff after a matching late answer do
  not read the rest of the strategy or the attempts in flight.
* Conditions of the earlier theorems: streams of one shape (`SameShape`), bounded payoffs
  (`Bounded`); in `joint_made` the conditions of `Late.late_made`, of which the conditions on the
  strategy stand on the strategy `X0` itself (`XPlan.SkipsFrom`, `XPlan.Reserved`).

## What is not here

* For payoffs that read the sender's wait marks there is no bound in this module. It was
  obtained later, in `Mark.lean`: the theorems `wait_joint_…` with the same numbers and without
  the conditions `Settle.BlindL`, `Settle.BlindC`.
* There is no lemma on reducing a strategy to the form `XTame` without loss.
* There are no theorems here about a chain of any number of sessions for the joint game:
  `joint_made` and `joint_made_bad` are a step for one session with a rollover, and the next
  stage in them is a parameter. The chains are assembled in `Rollover.lean`, `ChainBad.lean`,
  `Compose.lean` for the earlier games, and for the joint game in `JointChain.lean` (stage
  M62).
* There is no comparison of supplied keys with random strings (`Handout.lean`), no game on a
  stream, and no game with a ticket of the device for the joint game. The comparison of supplied
  keys for the joint game is in the modules `Fresh.lean`, `JointTwo.lean` and `JointChain.lean`,
  the rollover step on a stream in `JointChain.lean`.
* The adversary's memory is not a separate state of the game but a record in the log, as in
  `Recall.lean`. That the record is "the same strategy with memory" is justified by two facts:
  exactly what the game passed to the rest of the strategy is recorded (the definition
  `recordX`), and the record changes only the log (`recordX_free`). The next stage in the
  theorems is a function of the log in which these records are present. There are no separate
  steps of the form `Recall.recall_made` for the joint game, nor a lemma that `Recall.heard` on
  the log of the joint game yields the codes of what was read; the codes and the records of the
  strategy itself are distinguishable if the strategy `A` makes no deliveries under numbers from
  `N + 2`.
* What the definition of the strategies `Routes.XPlan` does not provide remains: all reads
  happen when an attempt is sent, the number of reads is named before the first read, and there
  is no reading of a route after sending. There is no lemma that every ordinary strategy is
  represented by a strategy `XPlan` with the same count; for ordinary strategies the theorems of
  `Known.lean` remain.
* The discrepancies of the games `Settle.veilF` and `Known.veilK` with the device that are named
  in those modules remain.
-/

namespace Retry
namespace Joint

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len)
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
open Retry.LateAcc
open Retry.Routes
open Retry.Settle
open Retry.Known

/-! ## Permutation of routes and marks of what was read -/

section Tapes

variable {L w : Nat}

/-- Whether the packet on this route has been replaced and whether the route has not been read:
the contribution of one route to `LateAcc.swapped`. -/
def hit (b : Bool) (e : Edit L) : Bool := swapped (.cons b .nil) (.cons e .nil)

theorem swapped_cons {j : Nat} (b : Bool) (e : Edit L) (t : Tape Bool j) (es : Tape (Edit L) j) :
    swapped (.cons b t) (.cons e es) = (hit b e || swapped t es) := by
  cases b <;> cases e <;> rfl

theorem swapped_insert : ∀ {j : Nat} (ρ : Nat) (b : Bool) (e : Edit L) (t : Tape Bool j)
    (es : Tape (Edit L) j),
    swapped (insertAt ρ b t) (insertAt ρ e es) = (hit b e || swapped t es)
  | 0, ρ, b, e, .nil, .nil => by
    rw [insert_nil, insert_nil]
    exact swapped_cons b e .nil .nil
  | _+1, 0, b, e, t, es => swapped_cons b e t es
  | _+1, ρ+1, b, e, .cons b0 t, .cons e0 es => by
    show swapped (.cons b0 (insertAt ρ b t)) (.cons e0 (insertAt ρ e es)) =
      (hit b e || swapped (.cons b0 t) (.cons e0 es))
    rw [swapped_cons, swapped_cons, swapped_insert ρ b e t es]
    cases hit b0 e0 <;> cases hit b e <;> rfl

/-- A replacement on an unread route does not depend on the order of routes: the marks and the
edits are permuted together. -/
theorem swapped_unarr : ∀ {j : Nat} (ρs : List Nat) (t : Tape Bool j) (es : Tape (Edit L) j),
    swapped (unarr ρs t) es = swapped t (arr ρs es)
  | _, [], _, _ => rfl
  | 0, _ :: _, .nil, .nil => rfl
  | j+1, ρ :: rest, .cons b t, es => by
    have he : es = insertAt ρ (extract ρ es).1 (extract ρ es).2 := (insert_extract ρ es).symm
    show swapped (insertAt ρ b (unarr rest t)) es =
      swapped (.cons b t) (.cons (extract ρ es).1 (arr rest (extract ρ es).2))
    rw [swapped_cons, ← swapped_unarr rest t (extract ρ es).2]
    conv => lhs; rw [he]
    rw [swapped_insert]

theorem firstN_zero : ∀ j : Nat, firstN 0 j = noTaps j
  | 0 => rfl
  | j+1 => by
    show Tape.cons false (firstN 0 j) = Tape.cons false (noTaps j)
    rw [firstN_zero j]

/-- The marks of the routes read by the rule are the marks of the first `n` routes returned to
the places named by the rule. -/
theorem marks_unarr : ∀ (n : Nat) (rule : Seen L w → Nat) {j : Nat} (P : Tape (BitVec L) j)
    (τ : Tape (BitVec w) j),
    marks n rule (unarr (path n rule (front n P τ)) P) (unarr (path n rule (front n P τ)) τ) =
      unarr (path n rule (front n P τ)) (firstN n j)
  | 0, _, j, _, _ => (firstN_zero j).symm
  | _+1, _, 0, .nil, .nil => rfl
  | n+1, rule, j+1, .cons p ps, .cons t ts => by
    show marks (n+1) rule
        (insertAt (rule []) p
          (unarr (path n (fun us => rule ((p, t) :: us)) (front n ps ts)) ps))
        (insertAt (rule []) t
          (unarr (path n (fun us => rule ((p, t) :: us)) (front n ps ts)) ts)) =
      insertAt (rule []) true
        (unarr (path n (fun us => rule ((p, t) :: us)) (front n ps ts)) (firstN n j))
    rw [marks, extract_insert, extract_insert,
      marks_unarr n (fun us => rule ((p, t) :: us)) ps ts]

theorem observe_insert : ∀ {j : Nat} (ρ : Nat) (b : Bool) (p : BitVec L) (t : Tape Bool j)
    (P : Tape (BitVec L) j),
    observe (insertAt ρ b t) (insertAt ρ p P) =
      insertAt ρ (if b then some p else none) (observe t P)
  | 0, ρ, b, p, .nil, .nil => by
    rw [insert_nil, insert_nil]
    exact (insert_nil ρ (if b then some p else none)).symm
  | _+1, 0, _, _, _, _ => rfl
  | _+1, ρ+1, b, p, .cons b0 t, .cons p0 P => by
    show Tape.cons (if b0 then some p0 else none) (observe (insertAt ρ b t) (insertAt ρ p P)) =
      Tape.cons (if b0 then some p0 else none)
        (insertAt ρ (if b then some p else none) (observe t P))
    rw [observe_insert ρ b p t P]

/-- What was read in flight is permuted together with the routes. -/
theorem observe_unarr : ∀ {j : Nat} (ρs : List Nat) (t : Tape Bool j) (P : Tape (BitVec L) j),
    observe (unarr ρs t) (unarr ρs P) = unarr ρs (observe t P)
  | _, [], _, _ => rfl
  | 0, _ :: _, .nil, .nil => rfl
  | _+1, ρ :: rest, .cons b t, .cons p P => by
    show observe (insertAt ρ b (unarr rest t)) (insertAt ρ p (unarr rest P)) =
      insertAt ρ (if b then some p else none) (unarr rest (observe t P))
    rw [observe_insert, observe_unarr rest t P]

/-- The contribution of one route to the correction `LateAcc.drift`. -/
def gain (o : Option (BitVec L)) (e : Edit L) : BitVec L := drift (.cons o .nil) (.cons e .nil)

theorem drift_cons {j : Nat} (o : Option (BitVec L)) (e : Edit L)
    (obs : Tape (Option (BitVec L)) j) (es : Tape (Edit L) j) :
    drift (.cons o obs) (.cons e es) = gain o e ^^^ drift obs es := by
  cases e <;> cases o <;> simp [gain, drift]

theorem drift_insert : ∀ {j : Nat} (ρ : Nat) (o : Option (BitVec L)) (e : Edit L)
    (obs : Tape (Option (BitVec L)) j) (es : Tape (Edit L) j),
    drift (insertAt ρ o obs) (insertAt ρ e es) = gain o e ^^^ drift obs es
  | 0, ρ, o, e, .nil, .nil => by
    rw [insert_nil, insert_nil]
    exact drift_cons o e .nil .nil
  | _+1, 0, o, e, obs, es => drift_cons o e obs es
  | _+1, ρ+1, o, e, .cons o0 obs, .cons e0 es => by
    show drift (.cons o0 (insertAt ρ o obs)) (.cons e0 (insertAt ρ e es)) =
      gain o e ^^^ drift (.cons o0 obs) (.cons e0 es)
    rw [drift_cons, drift_cons, drift_insert ρ o e obs es, ← BitVec.xor_assoc,
      ← BitVec.xor_assoc, BitVec.xor_comm (gain o0 e0) (gain o e)]

/-- The correction to the key does not depend on the order of routes: what was read and the
edits are permuted together. -/
theorem drift_unarr : ∀ {j : Nat} (ρs : List Nat) (obs : Tape (Option (BitVec L)) j)
    (es : Tape (Edit L) j),
    drift (unarr ρs obs) es = drift obs (arr ρs es)
  | _, [], _, _ => rfl
  | 0, _ :: _, .nil, .nil => rfl
  | j+1, ρ :: rest, .cons o obs, es => by
    have he : es = insertAt ρ (extract ρ es).1 (extract ρ es).2 := (insert_extract ρ es).symm
    show drift (insertAt ρ o (unarr rest obs)) es =
      drift (.cons o obs) (.cons (extract ρ es).1 (arr rest (extract ρ es).2))
    rw [drift_cons, ← drift_unarr rest obs (extract ρ es).2]
    conv => lhs; rw [he]
    rw [drift_insert]

end Tapes

/-! ## The game with a late answer does not distinguish the names of the routes -/

section Sym

variable {K : Type} {d v w c m : Nat}

theorem swap_same {L : Nat} (ρs : List Nat) (fA fB : VFlight L w m)
    (ht : fA.taps = unarr ρs fB.taps) (edits : Tape (Edit L) (m+1)) :
    swapped fA.taps edits = swapped fB.taps (arr ρs edits) := by
  rw [ht, swapped_unarr]

theorem dkey_same {L : Nat} (ρs : List Nat) (fA fB : VFlight L w m) (hr : Rel ρs fA fB)
    (edits : Tape (Edit L) (m+1)) :
    combine (deliver edits fA.packets) = combine (deliver (arr ρs edits) fB.packets) := by
  rw [hr.1, deliver_unarr]

/-- The answer rule `Known.fixF` is the same for two attempts that differ by a permutation of
routes, if the edits are permuted in the same way: both the condition "there is no replacement
on an unread route" and the correction to the string do not depend on the order of routes. -/
theorem fix_same (ρs : List Nat) (fA fB : VFlight (((d + v) + c) + (w + w)) w m)
    (hr : Rel ρs fA fB) (ht : fA.taps = unarr ρs fB.taps)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) :
    fixF (d := d) (v := v) fA edits echo = fixF (d := d) (v := v) fB (arr ρs edits) echo := by
  unfold fixF fixEcho
  rw [ht, hr.1, swapped_unarr, observe_unarr, drift_unarr]

/-- The count of the game `Known.veilK` does not change if the routes of an attempt in flight are
permuted together with the edits that the strategy names for it. Unlike `Routes.veilT_rearr`,
the marks of the routes being read are permuted as well: the game reads them on delivery - from
them it is decided whether the adversary knows Alice's string (`LateAcc.swapped`), and the
correction to the string is computed (`LateAcc.drift`). Condition: neither the continuation
after a stop nor the payoff after a matching late answer reads the rest of the strategy or the
attempts in flight (`Routes.Flat`). -/
theorem veilK_rearr (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K)
    (i : Nat) (ρs : List Nat)
    (fA fB : VFlight (((d + v) + c) + (w + w)) w m) (hr : Rel ρs fA fB)
    (ht : fA.taps = unarr ρs fB.taps) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilK hash h txt Lf Cf Mf k s mm air lost g st hist Q pool
          (Defer.upd fl i (some fA)) pa mu pb =
        veilK hash h txt Lf Cf Mf k s mm air lost g st hist (rearr ρs i Q) pool
          (Defer.upd fl i (some fB)) pa mu pb
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht (next (0, 0)) s mm air lost g st
        hist pool fl pa mu pb)
    split
    · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht (next (0, 0)) s mm air lost
        g st hist pool fl pa mu pb
    · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht _ s mm air lost g _ hist
        pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht _ s mm air lost g _ _ pool fl
      pa mu pb
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb => by
    by_cases hj : j = i
    · rw [rearr, ite_eq_left hj]
      simp only [veilK]
      split
      · rw [hj]
        simp only [Defer.upd_idem]
      · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht refused s mm air lost g
          st hist pool fl pa mu pb
    · rw [rearr, ite_eq_right hj]
      simp only [veilK]
      split
      · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
        refine mass_congr _ (fun P => ?_)
        refine mass_congr _ (fun sm => ?_)
        rw [Defer.upd_comm fl i j (some fA) _ (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some fB) _ (fun hh => hj hh.symm)]
        exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht _ s mm (j :: air) lost g
          st hist _ _ pa _ pb
      · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht refused s mm air lost g
          st hist pool fl pa mu pb
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb => by
    by_cases hj : j = i
    · rw [rearr, ite_eq_left hj]
      simp only [veilK]
      split
      · rw [hj, Defer.upd_same, Defer.upd_same]
        simp only [feed]
        rw [fix_same ρs fA fB hr ht edits echo, acc_same hash k _ ρs fA fB hr edits tagEdits,
          their_same hash k _ ρs fA fB hr edits tagEdits, key_same ρs fA fB hr,
          swap_same ρs fA fB ht edits, dkey_same ρs fA fB hr edits,
          Defer.upd_idem, Defer.upd_idem]
      · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht absent s mm air lost g
          st hist pool fl pa mu pb
    · rw [rearr, ite_eq_right hj]
      simp only [veilK]
      split
      · rw [Defer.upd_other fl i j _ hj, Defer.upd_other fl i j _ hj]
        refine feed_same _ _ _ _ _ (fun f => ?_) rfl
        rw [Defer.upd_comm fl i j (some fA) none (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some fB) none (fun hh => hj hh.symm)]
        exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht _ _ _ _ _ _ _ hist _ _ _
          _ _
      · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht absent s mm air lost g
          st hist pool fl pa mu pb
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    split
    · by_cases hj : j = i
      · rw [hj, Defer.upd_same, Defer.upd_same]
        simp only [feed]
        rw [key_same ρs fA fB hr]
        split
        · exact hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next s mm air
            (i :: lost) g st hist pool fl pa mu pb
      · rw [Defer.upd_other fl i j _ hj, Defer.upd_other fl i j _ hj]
        refine feed_same _ _ _ _ _ (fun f => ?_)
          (veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next s mm air (j :: lost) g
            st hist pool fl pa mu pb)
        split
        · exact hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next s mm air
            (j :: lost) g st hist pool fl pa mu pb
    · refine feed_same _ _ _ _ _ (fun y => ?_) ?_
      · split
        · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · refine feed_same _ _ _ _ _ (fun x => ?_)
            (veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g st
              hist pool fl pa mu _)
          split
          · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
          · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g
              st hist pool fl _ mu _
      · refine feed_same _ _ _ _ _ (fun x => ?_)
          (veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g st hist
            pool fl pa mu pb)
        split
        · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g st
            hist pool fl _ mu pb
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    exact feed_same _ _ _ _ _
      (fun ok => veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht _ _ mm air lost _ st
        hist pool fl pa mu pb)
      (veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht (next false) s mm air lost g st
        hist pool fl pa mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air air g st hist
      pool fl [] mu []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    exact veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g st hist
      pool fl pa mu pb
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [rearr, veilK]
    exact solo_same _ _ _ _ _ _ _ _ _
      (hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _)
      (fun rest => veilK_rearr hash h txt Lf Cf Mf hF hM k i ρs fA fB hr ht next _ mm air lost g
        st hist rest fl pa mu pb)

end Sym

/-! ## The joint game: route choice by what was read, late answer, knowledge of the string -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The joint game. The strategies are `Routes.XPlan`: when an attempt is sent, the adversary
reads the routes one at a time and chooses the next one from what has already been read. The
play is the game `Known.veilK`: Alice's string, where the adversary knows it, need not be
assigned on delivery; a late answer is compared with Alice's string when the adversary does not
know it (the lists `pa`, `pb`), and clears her wait if it is not counted as matching. The game
differs from `Known.veilK` in two places, as `Routes.veilQ` differs from `Adaptive.veilT`: at a
sending step the rest of the strategy receives what was read by the rule (`Routes.reads`), and
the table of attempts in flight records the marks of the routes actually read (`Routes.marks`);
at the stop points the continuation `Cf` and the payoff `Mf` receive the rest of the strategy
in the translation `Routes.tr`.

The marks of the routes read are read here by the game itself: on delivery they decide whether
the packet on an unread route has been replaced (`LateAcc.swapped`), that is, whether the
adversary knows Alice's string, and the correction to the string is computed
(`LateAcc.drift`). The adversary's memory is not built into the game as a separate state: the
strategy writes what was read into the log by `deliver` steps (`recordX`). -/

def veilJ {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → XPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Pending c → List Nat → Pending c → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _, _, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl, pa, mu, pb =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilJ hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
        else
          veilJ hash h txt Lf Cf Mf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pa mu pb)
      (veilJ hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu, pb =>
    veilJ hash h txt Lf Cf Mf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .start i n rule next refused, pool, fl, pa, mu,
      pb =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilJ hash h txt Lf Cf Mf k s mm (i :: air) lost g st hist
              (next (reads n rule P (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, marks n rule P (split (tag (hash k) a (combine P)) sm), P,
                split (tag (hash k) a (combine P)) sm⟩)) pa (without i mu) pb)
        0
    else veilJ hash h txt Lf Cf Mf k s mm air lost g st hist refused pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu, pb =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilJ hash h txt Lf Cf Mf k
          (step s (.attempt i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)))
          ((i, if (vEcho (lost.contains i) (fixF f edits echo)
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (vReply (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                  (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))).isSome
              then some (vAck (lost.contains i) (fixF f edits echo)
                (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
                (outOf (combine f.packets))
                (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
              else none) :: mm)
          (without i air) (without i lost)
          (g.tried s i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits))
          (vGrow st
            (vAck (lost.contains i) (fixF f edits echo)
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
            (vAck (lost.contains i) (fixF f edits echo)
              (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
              (outOf (combine f.packets))
              (outOf (vTheir hash k (look (none, none) i pool).2 f edits tagEdits)))
            (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (combine f.packets)
            (vTheir hash k (look (none, none) i pool).2 f edits tagEdits))
          (Defer.upd fl i none)
          (paLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (lost.contains i) ((fixF f edits echo) false none).isNone (mu.contains i)
            (confOf (d := d) (v := v) (outOf (combine f.packets))) pa)
          (without i mu)
          (pbLand i (vAcc hash k (look (none, none) i pool).2 f edits tagEdits)
            (swapped f.taps edits) (lost.contains i)
            ((fixF f edits echo) true (some (confOf (d := d) (v := v)
              (outOf (combine (deliver edits f.packets)))))).isNone
            (mu.contains i) (confOf (d := d) (v := v) (outOf (combine f.packets))) pb)) 0
    else veilJ hash h txt Lf Cf Mf k s mm air lost g st hist absent pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu, pb =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist (tr next) pool fl
          else veilJ hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
        (veilJ hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
    else
      feed (paFind i pb)
        (fun y => if z = y then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
          else feed (paFind i pa)
            (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
              else veilJ hash h txt Lf Cf Mf k (step s (.confirm i false))
                mm air lost g st hist next pool fl
                (paDrop i pa) mu (paDrop i pb))
            (veilJ hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl pa mu
              (paDrop i pb)))
        (feed (paFind i pa)
          (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist (tr next) pool fl
            else veilJ hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl
              (paDrop i pa) mu pb)
          (veilJ hash h txt Lf Cf Mf k (step s (.confirm i false))
            mm air lost g st hist next pool fl pa mu pb))
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu, pb =>
    feed (memoFind i mm)
      (fun ok => veilJ hash h txt Lf Cf Mf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu pb)
      (veilJ hash h txt Lf Cf Mf k s mm air lost g st hist (next false) pool fl pa mu pb)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu, _ =>
    veilJ hash h txt Lf Cf Mf k (step s .restartA) mm air air g st hist next pool fl [] mu []
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu, pb =>
    veilJ hash h txt Lf Cf Mf k (step s .restartB) mm air lost g st hist next pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu, pb =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist (tr next) pool fl)
      (fun rest =>
        veilJ hash h txt Lf Cf Mf k (step s (.stray i)) mm air lost g st hist next rest fl pa mu pb)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The sending step of the joint game. The sum over the randomness of the attempt of the count of
the game `Known.veilK` in which the routes are read by the rule equals the sum of the count of
the same game in which the first `n` routes are read and the edits in the rest of the strategy
are permuted. Condition: the continuation after a stop and the payoff after a matching late
answer do not read the rest of the strategy or the attempts in flight (`Routes.Flat`). -/
theorem start_joint (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K)
    (i n : Nat) (rule : Seen (((d + v) + c) + (w + w)) w → Nat) {e r q : Nat}
    (K' : Seen (((d + v) + c) + (w + w)) w → VPlan d v w c m e r q) (a : BitVec w)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
    (pb : Pending c) :
    mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          veilK hash h txt Lf Cf Mf k s mm air lost g st hist
            (K' (reads n rule P (split (tag (hash k) a (combine P)) sm))) pool
            (Defer.upd fl i (some ⟨a, marks n rule P (split (tag (hash k) a (combine P)) sm), P,
              split (tag (hash k) a (combine P)) sm⟩)) pa mu pb)) =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          veilK hash h txt Lf Cf Mf k s mm air lost g st hist
            (rearr (path n rule (seenO n (observe (firstN n (m+1)) P)
                (observe (firstN n (m+1)) (split (tag (hash k) a (combine P)) sm)))) i
              (K' (seenO n (observe (firstN n (m+1)) P)
                (observe (firstN n (m+1)) (split (tag (hash k) a (combine P)) sm))))) pool
            (Defer.upd fl i (some ⟨a, firstN n (m+1), P,
              split (tag (hash k) a (combine P)) sm⟩)) pa mu pb)) := by
  have conv : ∀ F : Tape (BitVec (((d + v) + c) + (w + w))) (m+1) → Tape (BitVec w) (m+1) → Nat,
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm => F P (split (tag (hash k) a (combine P)) sm))) =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) (m+1)) (fun τ =>
          if combine τ = tag (hash k) a (combine P) then F P τ else 0)) :=
    fun F => mass_congr _ (fun P =>
      Veil.mass_split_tape (tag (hash k) a (combine P)) (fun τ => F P τ))
  refine (conv (fun P τ => veilK hash h txt Lf Cf Mf k s mm air lost g st hist
    (K' (reads n rule P τ)) pool
    (Defer.upd fl i (some ⟨a, marks n rule P τ, P, τ⟩)) pa mu pb)).trans ?_
  refine Eq.trans ?_ (conv (fun P τ => veilK hash h txt Lf Cf Mf k s mm air lost g st hist
    (rearr (path n rule (seenO n (observe (firstN n (m+1)) P) (observe (firstN n (m+1)) τ))) i
      (K' (seenO n (observe (firstN n (m+1)) P) (observe (firstN n (m+1)) τ)))) pool
    (Defer.upd fl i (some ⟨a, firstN n (m+1), P, τ⟩)) pa mu pb)).symm
  refine (reads_front n rule (fun κ => tag (hash k) a κ)
    (fun vals V τV => veilK hash h txt Lf Cf Mf k s mm air lost g st hist (K' vals) pool
      (Defer.upd fl i (some ⟨a, marks n rule V τV, V, τV⟩)) pa mu pb)).trans ?_
  apply mass_congr
  intro P
  apply mass_congr
  intro τ
  rw [seen_observe]
  split
  · exact veilK_rearr hash h txt Lf Cf Mf hF hM k i (path n rule (front n P τ))
      ⟨a, marks n rule (unarr (path n rule (front n P τ)) P)
        (unarr (path n rule (front n P τ)) τ), unarr (path n rule (front n P τ)) P,
        unarr (path n rule (front n P τ)) τ⟩
      ⟨a, firstN n (m+1), P, τ⟩ ⟨rfl, rfl⟩ (marks_unarr n rule P τ) (K' (front n P τ)) s mm air
      lost g st hist pool fl pa mu pb
  · rfl

/-- The main equality of the joint game. The count of the game `veilJ` of a strategy that chooses
the routes to read from what has already been read equals the count of the game `Known.veilK`
of the ordinary strategy `tr A`, which reads the first routes in a row. In both games Alice's
string, where the adversary knows it, need not be assigned on delivery, and a late answer that
is not counted as matching clears Alice's wait. It holds for every hash key, every supply of
masks, any state, attempts in flight and lists of waits, for any rule for choosing a block and
any leaf payoff. Condition: the continuation after a stop and the payoff after a matching late
answer do not read the rest of the strategy or the attempts in flight (`Routes.Flat`). -/
theorem joint_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      veilJ hash h txt Lf Cf Mf k s mm air lost g st hist A pool fl pa mu pb =
        veilK hash h txt Lf Cf Mf k s mm air lost g st hist (tr A) pool fl pa mu pb
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (joint_exact hash h txt Lf Cf Mf hF hM k (next (0, 0)) s mm air lost g st hist pool fl pa
        mu pb)
    split
    · exact joint_exact hash h txt Lf Cf Mf hF hM k (next (0, 0)) s mm air lost g st hist pool
        fl pa mu pb
    · exact joint_exact hash h txt Lf Cf Mf hF hM k _ s mm air lost g _ hist pool fl pa mu pb
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    exact joint_exact hash h txt Lf Cf Mf hF hM k _ s mm air lost g _ _ pool fl pa mu pb
  | _, _, _, .start i n rule next refused, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb => by
    simp only [veilJ, tr, veilK]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine Eq.trans (mass_congr _ (fun P => mass_congr _ (fun sm =>
        joint_exact hash h txt Lf Cf Mf hF hM k _ s mm (i :: air) lost g st hist _ _ pa _
          pb))) ?_
      exact start_joint hash h txt Lf Cf Mf hF hM k i n rule (fun vals => tr (next vals)) a s
        mm (i :: air) lost g st hist _ fl pa _ pb
    · exact joint_exact hash h txt Lf Cf Mf hF hM k refused s mm air lost g st hist pool fl pa
        mu pb
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact joint_exact hash h txt Lf Cf Mf hF hM k _ _ _ _ _ _ _ hist _ _ _ _ _
    · exact joint_exact hash h txt Lf Cf Mf hF hM k absent s mm air lost g st hist pool fl pa
        mu pb
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (joint_exact hash h txt Lf Cf Mf hF hM k next s mm air (i :: lost) g st hist pool fl pa
          mu pb)
      split
      · rfl
      · exact joint_exact hash h txt Lf Cf Mf hF hM k next s mm air (i :: lost) g st hist pool
          fl pa mu pb
    · refine feed_same _ _ _ _ _ (fun y => ?_) ?_
      · split
        · rfl
        · refine feed_same _ _ _ _ _ (fun x => ?_)
            (joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist pool fl pa mu
              _)
          split
          · rfl
          · exact joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist pool fl
              _ mu _
      · refine feed_same _ _ _ _ _ (fun x => ?_)
          (joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist pool fl pa mu
            pb)
        split
        · rfl
        · exact joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist pool fl _
            mu pb
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    exact feed_same _ _ _ _ _
      (fun ok => joint_exact hash h txt Lf Cf Mf hF hM k _ _ mm air lost _ st hist pool fl pa
        mu pb)
      (joint_exact hash h txt Lf Cf Mf hF hM k (next false) s mm air lost g st hist pool fl pa
        mu pb)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    exact joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air air g st hist pool fl [] mu []
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    exact joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist pool fl pa mu pb
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb => by
    simp only [veilJ, tr, veilK]
    exact solo_same _ _ _ _ _ _ _ _ _ rfl
      (fun rest => joint_exact hash h txt Lf Cf Mf hF hM k next _ mm air lost g st hist rest fl
        pa mu pb)

end Game

/-! ## The condition on a strategy under translation and annotation -/

section Kit

variable {K : Type} {d v w c m : Nat}

/-- A strategy with route choice has no step `confirm i`, in any branch. -/
def XNoConfirm (i : Nat) : {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, XNoConfirm i (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, XNoConfirm i (next ok)
  | _, _, _, .start _ _ _ next refused =>
    (∀ vals, XNoConfirm i (next vals)) ∧ XNoConfirm i refused
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, XNoConfirm i (next acc rp)) ∧ XNoConfirm i absent
  | _, _, _, .early _ _ next => XNoConfirm i next
  | _, _, _, .confirm j next => j ≠ i ∧ ∀ b, XNoConfirm i (next b)
  | _, _, _, .restartA next => XNoConfirm i next
  | _, _, _, .restartB next => XNoConfirm i next
  | _, _, _, .solo _ _ _ next => XNoConfirm i next

/-- The condition `Settle.Tame` for strategies with route choice: after each step `early i z`
there are no steps `confirm i`. -/
def XTame : {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, XTame (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, XTame (next ok)
  | _, _, _, .start _ _ _ next refused => (∀ vals, XTame (next vals)) ∧ XTame refused
  | _, _, _, .land _ _ _ _ next absent => (∀ acc rp, XTame (next acc rp)) ∧ XTame absent
  | _, _, _, .early i _ next => XNoConfirm i next ∧ XTame next
  | _, _, _, .confirm _ next => ∀ b, XTame (next b)
  | _, _, _, .restartA next => XTame next
  | _, _, _, .restartB next => XTame next
  | _, _, _, .solo _ _ _ next => XTame next

theorem noConfirm_rearr (x : Nat) (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q), NoConfirm x Q → NoConfirm x (rearr ρs i Q)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => noConfirm_rearr x ρs i (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => noConfirm_rearr x ρs i (next ok) (h ok)
  | _, _, _, .start j taps next refused, h => by
    rw [rearr]
    split
    · exact ⟨h.1, noConfirm_rearr x ρs i refused h.2⟩
    · exact ⟨fun ko to => noConfirm_rearr x ρs i (next ko to) (h.1 ko to),
        noConfirm_rearr x ρs i refused h.2⟩
  | _, _, _, .land j _ _ _ next absent, h => by
    rw [rearr]
    split
    · exact ⟨h.1, noConfirm_rearr x ρs i absent h.2⟩
    · exact ⟨fun acc rp => noConfirm_rearr x ρs i (next acc rp) (h.1 acc rp),
        noConfirm_rearr x ρs i absent h.2⟩
  | _, _, _, .early _ _ next, h => noConfirm_rearr x ρs i next h
  | _, _, _, .confirm _ next, h => ⟨h.1, fun b => noConfirm_rearr x ρs i (next b) (h.2 b)⟩
  | _, _, _, .restartA next, h => noConfirm_rearr x ρs i next h
  | _, _, _, .restartB next, h => noConfirm_rearr x ρs i next h
  | _, _, _, .solo _ _ _ next, h => noConfirm_rearr x ρs i next h

theorem tame_rearr (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q), Tame Q → Tame (rearr ρs i Q)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => tame_rearr ρs i (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => tame_rearr ρs i (next ok) (h ok)
  | _, _, _, .start j taps next refused, h => by
    rw [rearr]
    split
    · exact ⟨h.1, tame_rearr ρs i refused h.2⟩
    · exact ⟨fun ko to => tame_rearr ρs i (next ko to) (h.1 ko to),
        tame_rearr ρs i refused h.2⟩
  | _, _, _, .land j _ _ _ next absent, h => by
    rw [rearr]
    split
    · exact ⟨h.1, tame_rearr ρs i absent h.2⟩
    · exact ⟨fun acc rp => tame_rearr ρs i (next acc rp) (h.1 acc rp),
        tame_rearr ρs i absent h.2⟩
  | _, _, _, .early j _ next, h => ⟨noConfirm_rearr j ρs i next h.1, tame_rearr ρs i next h.2⟩
  | _, _, _, .confirm _ next, h => fun b => tame_rearr ρs i (next b) (h b)
  | _, _, _, .restartA next, h => tame_rearr ρs i next h
  | _, _, _, .restartB next, h => tame_rearr ρs i next h
  | _, _, _, .solo _ _ _ next, h => tame_rearr ρs i next h

theorem noConfirm_tr (x : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), XNoConfirm x A → NoConfirm x (tr A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => noConfirm_tr x (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => noConfirm_tr x (next ok) (h ok)
  | _, _, _, .start i n _ next refused, h =>
    ⟨fun o1 o2 => noConfirm_rearr x _ i _ (noConfirm_tr x (next (seenO n o1 o2)) (h.1 _)),
      noConfirm_tr x refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => noConfirm_tr x (next acc rp) (h.1 acc rp), noConfirm_tr x absent h.2⟩
  | _, _, _, .early _ _ next, h => noConfirm_tr x next h
  | _, _, _, .confirm _ next, h => ⟨h.1, fun b => noConfirm_tr x (next b) (h.2 b)⟩
  | _, _, _, .restartA next, h => noConfirm_tr x next h
  | _, _, _, .restartB next, h => noConfirm_tr x next h
  | _, _, _, .solo _ _ _ next, h => noConfirm_tr x next h

/-- Translation preserves the condition: if a strategy with route choice does not place a step
`confirm i` after a step `early i`, then neither does its translation. -/
theorem tame_tr : ∀ {e r q : Nat} (A : XPlan d v w c m e r q), XTame A → Tame (tr A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => tame_tr (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => tame_tr (next ok) (h ok)
  | _, _, _, .start i n _ next refused, h =>
    ⟨fun o1 o2 => tame_rearr _ i _ (tame_tr (next (seenO n o1 o2)) (h.1 _)),
      tame_tr refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => tame_tr (next acc rp) (h.1 acc rp), tame_tr absent h.2⟩
  | _, _, _, .early i _ next, h => ⟨noConfirm_tr i next h.1, tame_tr next h.2⟩
  | _, _, _, .confirm _ next, h => fun b => tame_tr (next b) (h b)
  | _, _, _, .restartA next, h => tame_tr next h
  | _, _, _, .restartB next, h => tame_tr next h
  | _, _, _, .solo _ _ _ next, h => tame_tr next h

theorem noConfirm_annotate (N : Nat) (tk : Nat → Bool) (x : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), NoConfirm x P → NoConfirm x (annotate N tk P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ j next, h => by
    rw [annotate]
    split
    · exact fun _ p => noConfirm_annotate N tk x (next p) (h p)
    · exact fun p => noConfirm_annotate N tk x (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => noConfirm_annotate N tk x (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => noConfirm_annotate N tk x (next ko to) (h.1 ko to),
      noConfirm_annotate N tk x refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp _ => noConfirm_annotate N tk x (next acc rp) (h.1 acc rp),
      noConfirm_annotate N tk x absent h.2⟩
  | _, _, _, .early _ _ next, h => noConfirm_annotate N tk x next h
  | _, _, _, .confirm _ next, h => ⟨h.1, fun b =>
    match b with
    | true => fun _ => noConfirm_annotate N tk x (next true) (h.2 true)
    | false => noConfirm_annotate N tk x (next false) (h.2 false)⟩
  | _, _, _, .restartA next, h => noConfirm_annotate N tk x next h
  | _, _, _, .restartB next, h => noConfirm_annotate N tk x next h
  | _, _, _, .solo _ _ _ next, h => noConfirm_annotate N tk x next h

/-- The annotation `Transfer.annotate` preserves the condition `Settle.Tame`: it adds only
`deliver` steps. -/
theorem tame_annotate (N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Tame P → Tame (annotate N tk P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ j next, h => by
    rw [annotate]
    split
    · exact fun _ p => tame_annotate N tk (next p) (h p)
    · exact fun p => tame_annotate N tk (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => tame_annotate N tk (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => tame_annotate N tk (next ko to) (h.1 ko to), tame_annotate N tk refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp _ => tame_annotate N tk (next acc rp) (h.1 acc rp),
      tame_annotate N tk absent h.2⟩
  | _, _, _, .early i _ next, h =>
    ⟨noConfirm_annotate N tk i next h.1, tame_annotate N tk next h.2⟩
  | _, _, _, .confirm _ next, h => fun b =>
    match b with
    | true => fun _ => tame_annotate N tk (next true) (h true)
    | false => tame_annotate N tk (next false) (h false)
  | _, _, _, .restartA next, h => tame_annotate N tk next h
  | _, _, _, .restartB next, h => tame_annotate N tk next h
  | _, _, _, .solo _ _ _ next, h => tame_annotate N tk next h

/-! ### The payoffs of a session with a rollover do not read wait marks -/

theorem blind_allLeaf (N : Nat) :
    BlindL (allLeaf (d := d) (v := v) (w := w) (c := c) (m := m) N) :=
  fun _ _ _ _ _ _ _ _ => rfl

theorem blind_badLeaf (B L : LeafPay d v w c m) (hB : BlindL B) (hL : BlindL L) :
    BlindL (badLeaf B L) := by
  intro e s i air lost g st hist
  simp only [badLeaf]
  rw [hB e s i air lost g st hist, hL e s i air lost g st hist]

theorem blind_splitLeaf (A L : LeafPay d v w c m) (hA : BlindL A) (hL : BlindL L) :
    BlindL (splitLeaf A L) := by
  intro e s i air lost g st hist
  simp only [splitLeaf]
  rw [hA e s i air lost g st hist, hL e s i air lost g st hist]

/-- The list of keys that the device names for the next session does not depend on the wait
marks: from the ledger it reads the supplied keys and the list of attempts. -/
theorem blind_heldRule (p t : Nat) (s : Sys) (i : Nat) (st : State d v w c m) :
    heldRule p t (step s (.confirm i false)) st = heldRule p t s st := by
  have hh : (fun n => (heldKey n st).isSome && holdsA (step s (.confirm i false)) n) =
      (fun n => (heldKey n st).isSome && holdsA s n) :=
    funext fun n => by rw [reject_holdsA]
  unfold heldRule deviceList
  rw [confirm_tries, hh]

/-- The leaf payoff of a session with a rollover (`Rollover.rollLeaf`) does not read wait
marks. -/
theorem blind_rollLeaf (ctl : BitVec d → Bool) (NS : List Nat) (p t : Nat)
    (rho : List (Event d v w c m) → List (BitVec d) → List Bool)
    (gs : List (Event d v w c m) → List (List Bool))
    (H S : List (Event d v w c m) → List (BitVec d) → Nat)
    (R : List (Event d v w c m) → Nat) :
    BlindL (rollLeaf ctl NS p t rho gs H S R) := by
  intro e s i air lost g st hist
  simp only [rollLeaf]
  rw [blind_heldRule p t s i st]

end Kit

/-! ## The joint game from the start -/

section Start

variable {K : Type} {d v w c m : Nat}

/-- The joint game from the start: `p` shared masks, no attempts in flight and no waits. -/
def jointGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (A : XPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilJ hash h txt Lf Cf Mf k (init p) [] [] [] Watch.start State.start [] A pool
    (fun _ => none) [] [] []

/-- From the start, the count of the joint game equals the count of the game `LateAcc.accGame`
of the ordinary strategy `echoFix noTab (tr A)`, for every hash key and every supply of masks.
The translation `Routes.tr` replaces the choice of routes by what was read with reading the
first routes in a row; the translation `Known.echoFix` puts Alice's string into the answer rule
where the adversary knows it. There are three conditions. The strategy does not place a step
`confirm i` after a step `early i` (`XTame`). The rule for choosing a block and the three
payoffs do not read Alice's wait marks (`Settle.BlindT`, `BlindL`, `BlindC`). The continuation
after a stop and the payoff after a matching late answer do not read the rest of the strategy
or the attempts in flight (`Routes.Flat`). -/
theorem joint_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf)
    (bt : BlindT txt) (bl : BlindL Lf) (bc : BlindC Cf) (bm : BlindC Mf) (k : K) (p : Nat)
    {e r q : Nat} (A : XPlan d v w c m e r q) (tm : XTame A) (pool : List (MCell w)) :
    jointGame hash h txt Lf Cf Mf k p A pool =
      accGame hash h txt Lf Cf Mf k p (echoFix noTab (tr A)) pool :=
  (joint_exact hash h txt Lf Cf Mf hF hM k A (init p) [] [] [] Watch.start State.start [] pool
    (fun _ => none) [] [] []).trans
    (known_game hash h txt Lf Cf Mf hF hM bt bl bc bm k p (tr A) (tame_tr A tm) pool)

end Start

/-! ## Bounds for the joint game -/

section Top

variable {s w m : Nat}

/-- Transfer of the comparison of two worlds to the joint game: any bound of the form
`Rollover.SecTilt` for a pair of games `LateAcc.accGame` of the ordinary strategy
`echoFix noTab (tr A)` holds for the pair of joint games of the strategy `A`, with the same
number. The conditions are those of `joint_game`: `XTame` on the strategy; `BlindT`, `BlindL`,
`BlindC` and `Routes.Flat` on the rules for choosing a block and the payoffs of both worlds. -/
theorem joint_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : XTame A)
    (L0 L1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (t0 : BlindT txt0) (t1 : BlindT txt1)
    (l0 : ∀ kd, BlindL (L0 kd)) (l1 : ∀ kd, BlindL (L1 kd))
    (c0 : ∀ kd, BlindC (C0 kd)) (c1 : ∀ kd, BlindC (C1 kd))
    (d0 : ∀ kd, BlindC (D0 kd)) (d1 : ∀ kd, BlindC (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd))
    (ht : SecTilt s w p
      (fun kd k pool =>
        accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p (echoFix noTab (tr A)) pool)
      (fun kd k pool =>
        accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p (echoFix noTab (tr A)) pool)
      R β) :
    SecTilt s w p
      (fun kd k pool => jointGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p A pool)
      (fun kd k pool => jointGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p A pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p A pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_game hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) (fc0 kd) (fd0 kd) t0 (l0 kd) (c0 kd)
        (d0 kd) k p A tm pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p A pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_game hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) (fc1 kd) (fd1 kd) t1 (l1 kd) (c1 kd)
        (d1 kd) k p A tm pool
  rw [e0, e1]
  exact ht

/-- Transfer of an upper bound to the joint game: any bound of the form `ChainBad.SecBound` for
the game `LateAcc.accGame` of the strategy `echoFix noTab (tr A)` holds for the joint game of
the strategy `A`, with the same number. The conditions are those of `joint_game`: `XTame` on the
strategy; `BlindT`, `BlindL`, `BlindC` and `Routes.Flat` on the rule for choosing a block and
the payoffs. -/
theorem joint_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : XTame A)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (bt : BlindT txt) (bl : ∀ kd, BlindL (L kd)) (bc : ∀ kd, BlindC (C kd))
    (bd : ∀ kd, BlindC (D kd)) (fc : ∀ kd, Flat (C kd)) (fd : ∀ kd, Flat (D kd))
    (hb : SecBound s w p
      (fun kd k pool =>
        accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p (echoFix noTab (tr A)) pool) R β) :
    SecBound s w p
      (fun kd k pool => jointGame hash (dh kd) txt (L kd) (C kd) (D kd) k p A pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        jointGame hash (dh kd) txt (L kd) (C kd) (D kd) k p A pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p (echoFix noTab (tr A)) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      joint_game hash (dh kd) txt (L kd) (C kd) (D kd) (fc kd) (fd kd) bt (bl kd) (bc kd)
        (bd kd) k p A tm pool
  rw [e0]
  exact hb

/-- The last session in the joint game, comparison of two worlds: `19r + 3q + 4 · (p + 3r)`, the
number of `LateAcc.acc_carry_sec`. The adversary chooses the routes to read from what was read
and brings late answers to the sender. Conditions. In every sending the strategy reads at most
`m` routes out of `m + 1` (`XPlan.Incomplete`) and does not place a step `confirm i` after a
step `early i` (`XTame`). Two streams of one shape (`SameShape`). The payoffs `C0`, `C1`, `D0`,
`D1` are bounded by the number `M` (`Bounded`), and do not read Alice's wait marks
(`Settle.BlindC`), the rest of the strategy or the attempts in flight (`Routes.Flat`). -/
theorem joint_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (c0 : ∀ kd, BlindC (C0 kd)) (c1 : ∀ kd, BlindC (C1 kd))
    (f0 : ∀ kd, BlindC (D0 kd)) (f1 : ∀ kd, BlindC (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p A pool)
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p A pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) :=
  joint_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p A tm
    (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1 _ _
    (blind_stream codes0) (blind_stream codes1)
    (fun _ => blind_leafX M (seenV T)) (fun _ => blind_leafX M (seenV T)) c0 c1 f0 f1
    fc0 fc1 fd0 fd1
    (acc_carry_sec codes0 codes1 same p (echoFix noTab (tr A))
      (echoFix_incomplete _ _ (tr_incomplete A inc)) T M C0 C1 D0 D1 b0 b1 d0 d1)

/-- The last session in the joint game, bad outcome: `11r + 2q + 2 · (p + 3r)`, the number of
`LateAcc.acc_last_bad`. Conditions. In every sending the strategy reads at most `m` routes out
of `m + 1` (`XPlan.Incomplete`) and does not place a step `confirm i` after a step `early i`
(`XTame`). The payoff `D` after a matching late answer is at most one (`Bounded 1`), and does
not read Alice's wait marks (`Settle.BlindC`), the rest of the strategy or the attempts in
flight (`Routes.Flat`). -/
theorem joint_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) (tm : XTame A)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (bd : ∀ kd, BlindC (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p A
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) :=
  joint_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) (streamText codes) p A
    tm (fun _ => leafX 1 (onHist badSplit)) (fun _ => stopX 1 (onHist badSplit)) D _ _
    (blind_stream codes) (fun _ => blind_leafX 1 badSplit) (fun _ => blind_stopX 1 badSplit) bd
    (fun _ => flat_stopX 1 _) fd
    (acc_last_bad codes p (echoFix noTab (tr A)) (echoFix_incomplete _ _ (tr_incomplete A inc)) D
      hD)

/-- The joint game of a device that composes the blocks itself: `LateAcc.accMade`, in which the
play is the joint game of a strategy with route choice. -/
def jointMade (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    {e r q : Nat} (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => jointGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (Compose.madeText codes p T) (L kd)
    (afterMark (afters NS (codes.length + 2^(8 * (s+1))) (sumCont (List.range N) (C kd))))
    (D kd) k p A pool

/-- The joint game of an annotated strategy is the same function as `LateAcc.accMade` of the
annotated translation `echoFix noTab (tr X)`. The annotation is `Routes.annotateX`; it passes to
the `Transfer.annotate` of the translation (`Routes.tr_annotate`), commutes with the translation
`Known.echoFix` (`Known.echoFix_annotate`), and preserves the condition `Settle.Tame`
(`tame_annotate`). Conditions: `XTame`; the leaf payoffs, the payoffs `C` of the next stages and
the payoff `D` do not read Alice's wait marks; the payoffs `C` and `D` do not read the rest of
the strategy or the attempts in flight. -/
theorem joint_made_eq (codes : List (BitVec (8 * (s+1)))) (p : Nat)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1))) (NS : List Nat)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (N : Nat)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (R : Nat) (tk : Nat → Bool) {e r q : Nat}
    (X : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : XTame X)
    (bl : ∀ kd, BlindL (L kd)) (bc : ∀ kd i, BlindC (C kd i)) (fc : ∀ kd i, Flat (C kd i))
    (bd : ∀ kd, BlindC (D kd)) (fd : ∀ kd, Flat (D kd)) :
    jointMade codes p T NS L N C D (annotateX R tk X) =
      accMade codes p T NS L N C D (annotate R tk (echoFix noTab (tr X))) :=
  funext fun kd => funext fun k => funext fun pool =>
    (joint_exact (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Compose.madeText codes p T)
      (L kd) _ (D kd) (flat_afterMark _ (flat_afters _ (flat_sumCont _ _ (fc kd)) NS _)) (fd kd)
      k (annotateX R tk X) (init p) [] [] [] Watch.start State.start [] pool (fun _ => none) []
      [] []).trans (by
        rw [tr_annotate, ← echoFix_annotate]
        exact known_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (Compose.madeText codes p T) (L kd) _ (D kd)
          (flat_afterMark _ (flat_afters _ (flat_sumCont _ _ (fc kd)) NS _)) (fd kd)
          (blind_made codes p T) (bl kd)
          (blind_afterMark _ (blind_afters _ (blind_sumCont _ _ (bc kd)) NS _)) (bd kd) k p
          (annotate R tk (tr X)) (tame_annotate R tk _ (tame_tr X tm)) pool)

/-- A session with a rollover in which the blocks are composed by the device, in the joint game:
comparison of two worlds. The adversary chooses the routes to read from what was read and
brings late answers to the sender; it is not obliged to name the sender's string, where it
knows it, on delivery; a late answer that does not match clears the sender's wait. The next
stage is any pair of games with bound `β`. The number is the bound of `Late.late_made` with one
more added term `2 · (p + 3r)` for the late answers after accepted attempts.

The conditions are those of `Late.late_made`, and the conditions on the strategy stand on the
strategy `X0` itself: in every sending it reads at most `m` routes out of `m + 1`
(`XPlan.Incomplete`), does not request blocks with numbers from
`codes1.length + 2^(8 · (s + 1))` (`XPlan.SkipsFrom`), and makes no deliveries, `deliver`
steps, under the numbers `R` and `R + 1` (`XPlan.Reserved`). And in addition: the strategy does
not place a step `confirm i` after a step `early i` (`XTame`); the payoffs `A`, `B`, `C`, `D`
given by parameters do not read Alice's wait marks (`Settle.BlindL`, `Settle.BlindC`); the
payoffs `C` and `D` do not read the rest of the strategy or the attempts in flight
(`Routes.Flat`). -/
theorem joint_made (codes0 codes1 : List (BitVec (8 * (s+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk0 j)
    (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes1.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes1.length + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ0 Γ1 : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecTilt s w p2 (Γ0 ℓ z) (Γ1 ℓ z) N β)
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ N) (h1 : ∀ ℓ ys, H1 ℓ ys ≤ N)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ N)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (d0 : ∀ kd, Bounded N (D0 kd)) (d1 : ∀ kd, Bounded N (D1 kd))
    (qa0 : ∀ kd, BlindL (A0 kd)) (qa1 : ∀ kd, BlindL (A1 kd))
    (qb0 : ∀ kd, BlindL (B0 kd)) (qb1 : ∀ kd, BlindL (B1 kd))
    (qc0 : ∀ kd i, BlindC (C0 kd i)) (qc1 : ∀ kd i, BlindC (C1 kd i))
    (fc0 : ∀ kd i, Flat (C0 kd i)) (fc1 : ∀ kd i, Flat (C1 kd i))
    (qd0 : ∀ kd, BlindC (D0 kd)) (qd1 : ∀ kd, BlindC (D1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (jointMade codes0 p T (List.range R) (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
          (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0
        (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
      (jointMade codes1 p T (List.range R) (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
        (rollLeaf ctl (List.range R) p t
          (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
          (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1
        (annotateX R (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + 2 * (p + 3 * r) +
        2 * (p + 3 * r)) := by
  have e0 := joint_made_eq codes0 p T (List.range R)
    (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
        (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 D0 R
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0 tm
    (fun kd => blind_badLeaf _ _ (qb0 kd) (blind_splitLeaf _ _ (qa0 kd)
      (blind_rollLeaf _ _ _ _ _ _ _ _ _))) qc0 fc0 qd0 fd0
  have e1 := joint_made_eq codes1 p T (List.range R)
    (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
      (rollLeaf ctl (List.range R) p t
        (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
        (nextPay p2 (benchBits s w p2 rest) F Γ1) Rf))) N C1 D1 R
    (Compose.tkMade codes1.length (8 * (s+1)) kind tk0) X0 tm
    (fun kd => blind_badLeaf _ _ (qb1 kd) (blind_splitLeaf _ _ (qa1 kd)
      (blind_rollLeaf _ _ _ _ _ _ _ _ _))) qc1 fc1 qd1 fd1
  rw [e0, e1]
  exact acc_made codes0 codes1 p T (List.range R) _ _ N _ C0 C1 D0 D1 _
    (annotate_incomplete R _ _ (echoFix_incomplete _ _ (tr_incomplete X0 inc)))
    (Spare.leaf_le ctl R p t _ gs A0 B0 H0 _ Rf N a0 bb0 h0 (fun ℓ _ => (hΓ ℓ _).le0 _ _ _) hR)
    (Spare.leaf_le ctl R p t _ gs A1 B1 H1 _ Rf N a1 bb1 h1 (fun ℓ _ => (hΓ ℓ _).le1 _ _ _) hR)
    b0 b1 d0 d1
    (late_made codes0 codes1 hlen R t ht p hw tk0 ctl kind T hT link0 link1 tkIn hr
      (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
      (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
      (echoFix_reserved R _ _ (reserved_tr R X0 res)) p2 rest κ fit F hF gs
      a γ len hγ Γ0 Γ1 N β hΓ H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 D0 D1 d0
      d1)

/-- The same for the bad outcome: the bound of `Late.late_made_bad` with one more added term
`p + 3r`. The conditions are those of `Late.late_made_bad`, and the conditions on the strategy
stand on the strategy `X0` itself (`XPlan.Incomplete` - at most `m` routes out of `m + 1` in
every sending, `XPlan.SkipsFrom`, `XPlan.Reserved`). And in addition: `XTame`; the payoff `D`
after a matching late answer does not read wait marks, the rest of the strategy or the attempts
in flight. -/
theorem joint_made_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat)
    (ht : t ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (kind : Nat → Bool)
    (T : Nat → List Nat → List Nat → List Nat → BitVec (8 * (s+1)))
    (hT : ∀ x l tr sl, ctl (T x l tr sl) = kind x)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (X0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : X0.Incomplete) (sk : X0.SkipsFrom (codes.length + 2^(8 * (s+1))))
    (res : X0.Reserved R) (tm : XTame X0)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded N (D kd)) (qd : ∀ kd, BlindC (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (jointMade codes p T (List.range R) (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
        (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
          (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
        N (fun _ _ => allCont) D
        (annotateX R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) X0))
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q) + (p + 3 * r) +
        (p + 3 * r)) := by
  have e0 := joint_made_eq codes p T (List.range R)
    (fun _ => badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0)))) N
    (fun _ _ => allCont) D R (Compose.tkMade codes.length (8 * (s+1)) kind tk0) X0 tm
    (fun _ => blind_badLeaf _ _ (blind_allLeaf N) (blind_splitLeaf _ _ (blind_allLeaf N)
      (blind_rollLeaf _ _ _ _ _ _ _ _ _))) (fun _ _ => blind_allCont) (fun _ _ => flat_allCont)
    qd fd
  rw [e0]
  exact acc_made_bad codes p T (List.range R) _ N _ _ D _
    (annotate_incomplete R _ _ (echoFix_incomplete _ _ (tr_incomplete X0 inc)))
    (Spare.leaf_le ctl R p t _ gs (fun _ => allLeaf N) (fun _ => allLeaf N) (fun _ _ => N) _
      (fun _ => 0) N (fun _ _ _ _ _ _ _ _ => Nat.le_refl _)
      (fun _ _ _ _ _ _ _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
      (fun ℓ _ => (hΓ ℓ _).le _ _ _) (fun _ => Nat.zero_le _))
    (fun _ _ => allCont_bounded) hD
    (late_made_bad codes R t ht p hw tk0 ctl kind T hT link tkIn hr
      (echoFix noTab (tr X0)) (echoFix_incomplete _ _ (tr_incomplete X0 inc))
      (echoFix_skipsFrom _ _ _ (skipsFrom_tr _ X0 sk))
      (echoFix_reserved R _ _ (reserved_tr R X0 res)) p2 rest κ fit F hF gs a
      γ len hγ Γ N β hΓ D hD)

end Top

/-! ## The adversary's memory in the joint game -/

section Code

variable {L w : Nat}

/-- The code of what was read, in reading order: what was read is recovered from it
(`seenCode_inj`). -/
def seenCode : Seen L w → Nat
  | [] => 0
  | (p, t) :: vs => 1 + (p.toNat + 2^L * (t.toNat + 2^w * seenCode vs))

theorem seenCode_inj : ∀ (a b : Seen L w), seenCode a = seenCode b → a = b
  | [], [], _ => rfl
  | [], (p, t) :: vs, h => by
    have h2 : 0 = 1 + (p.toNat + 2^L * (t.toNat + 2^w * seenCode vs)) := h
    exact absurd h2.symm (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _)
  | (p, t) :: vs, [], h => by
    have h2 : 1 + (p.toNat + 2^L * (t.toNat + 2^w * seenCode vs)) = 0 := h
    exact absurd h2 (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _)
  | (p, t) :: vs, (p', t') :: vs', h => by
    have h2 : 1 + (p.toNat + 2^L * (t.toNat + 2^w * seenCode vs)) =
        1 + (p'.toNat + 2^L * (t'.toNat + 2^w * seenCode vs')) := h
    have b1 := Recall.base_inj (2^L) p.toNat p'.toNat _ _ p.isLt p'.isLt
      (Nat.add_left_cancel h2)
    have b2 := Recall.base_inj (2^w) t.toNat t'.toNat _ _ t.isLt t'.isLt b1.2
    rw [BitVec.eq_of_toNat_eq b1.1, BitVec.eq_of_toNat_eq b2.1, seenCode_inj vs vs' b2.2]

end Code

section Memory

variable {d v w c m : Nat}

/-- A strategy with route choice that after every sending that took place writes what was read
into the log: a `deliver` step under the number `N + 2 + seenCode vals` with a zero packet,
where `vals` is exactly what the game passed to the rest of the strategy. The numbers `N` and
`N + 1` are occupied by the annotation marks. This is `Recall.record` for the strategies
`Routes.XPlan`; the recording does not change the indices of the strategy. -/
def recordX (N : Nat) : {e r q : Nat} → XPlan d v w c m e r q → XPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next => .send n j (fun p => recordX N (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => recordX N (next ok))
  | _, _, _, .start i n rule next refused =>
    .start i n rule
      (fun vals => .deliver (N + 2 + seenCode vals) (0, 0) (fun _ => recordX N (next vals)))
      (recordX N refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => recordX N (next acc rp)) (recordX N absent)
  | _, _, _, .early i z next => .early i z (recordX N next)
  | _, _, _, .confirm i next => .confirm i (fun b => recordX N (next b))
  | _, _, _, .restartA next => .restartA (recordX N next)
  | _, _, _, .restartB next => .restartB (recordX N next)
  | _, _, _, .solo i key tg next => .solo i key tg (recordX N next)

theorem recordX_incomplete (N : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), A.Incomplete → (recordX N A).Incomplete
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => recordX_incomplete N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => recordX_incomplete N (next ok) (h ok)
  | _, _, _, .start _ _ _ next refused, h =>
    ⟨h.1, fun vals _ => recordX_incomplete N (next vals) (h.2.1 vals),
      recordX_incomplete N refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => recordX_incomplete N (next acc rp) (h.1 acc rp),
      recordX_incomplete N absent h.2⟩
  | _, _, _, .early _ _ next, h => recordX_incomplete N next h
  | _, _, _, .confirm _ next, h => fun b => recordX_incomplete N (next b) (h b)
  | _, _, _, .restartA next, h => recordX_incomplete N next h
  | _, _, _, .restartB next, h => recordX_incomplete N next h
  | _, _, _, .solo _ _ _ next, h => recordX_incomplete N next h

theorem recordX_skips (N j : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), A.Skips j → (recordX N A).Skips j
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => recordX_skips N j (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => recordX_skips N j (next ok) (h ok)
  | _, _, _, .start _ _ _ next refused, h =>
    ⟨fun vals _ => recordX_skips N j (next vals) (h.1 vals), recordX_skips N j refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => recordX_skips N j (next acc rp) (h.1 acc rp), recordX_skips N j absent h.2⟩
  | _, _, _, .early _ _ next, h => recordX_skips N j next h
  | _, _, _, .confirm _ next, h => fun b => recordX_skips N j (next b) (h b)
  | _, _, _, .restartA next, h => recordX_skips N j next h
  | _, _, _, .restartB next, h => recordX_skips N j next h
  | _, _, _, .solo _ _ _ next, h => recordX_skips N j next h

theorem recordX_reserved (N : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), A.Reserved N → (recordX N A).Reserved N
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => recordX_reserved N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => ⟨h.1, fun ok => recordX_reserved N (next ok) (h.2 ok)⟩
  | _, _, _, .start _ _ _ next refused, h =>
    ⟨fun vals => ⟨⟨by omega, by omega⟩, fun _ => recordX_reserved N (next vals) (h.1 vals)⟩,
      recordX_reserved N refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => recordX_reserved N (next acc rp) (h.1 acc rp),
      recordX_reserved N absent h.2⟩
  | _, _, _, .early _ _ next, h => recordX_reserved N next h
  | _, _, _, .confirm _ next, h => fun b => recordX_reserved N (next b) (h b)
  | _, _, _, .restartA next, h => recordX_reserved N next h
  | _, _, _, .restartB next, h => recordX_reserved N next h
  | _, _, _, .solo _ _ _ next, h => recordX_reserved N next h

theorem recordX_noConfirm (N x : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), XNoConfirm x A → XNoConfirm x (recordX N A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => recordX_noConfirm N x (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => recordX_noConfirm N x (next ok) (h ok)
  | _, _, _, .start _ _ _ next refused, h =>
    ⟨fun vals _ => recordX_noConfirm N x (next vals) (h.1 vals),
      recordX_noConfirm N x refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => recordX_noConfirm N x (next acc rp) (h.1 acc rp),
      recordX_noConfirm N x absent h.2⟩
  | _, _, _, .early _ _ next, h => recordX_noConfirm N x next h
  | _, _, _, .confirm _ next, h => ⟨h.1, fun b => recordX_noConfirm N x (next b) (h.2 b)⟩
  | _, _, _, .restartA next, h => recordX_noConfirm N x next h
  | _, _, _, .restartB next, h => recordX_noConfirm N x next h
  | _, _, _, .solo _ _ _ next, h => recordX_noConfirm N x next h

theorem recordX_tame (N : Nat) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q), XTame A → XTame (recordX N A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => recordX_tame N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => recordX_tame N (next ok) (h ok)
  | _, _, _, .start _ _ _ next refused, h =>
    ⟨fun vals _ => recordX_tame N (next vals) (h.1 vals), recordX_tame N refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => recordX_tame N (next acc rp) (h.1 acc rp), recordX_tame N absent h.2⟩
  | _, _, _, .early i _ next, h => ⟨recordX_noConfirm N i next h.1, recordX_tame N next h.2⟩
  | _, _, _, .confirm _ next, h => fun b => recordX_tame N (next b) (h b)
  | _, _, _, .restartA next, h => recordX_tame N next h
  | _, _, _, .restartB next, h => recordX_tame N next h
  | _, _, _, .solo _ _ _ next, h => recordX_tame N next h

/-- A strategy with recording of what was read satisfies all the conditions of the theorems of
the joint game on the strategy if the original one does: it reads at most `m` routes in a
sending, does not request blocks with numbers from `j`, makes no deliveries under the numbers
`N` and `N + 1`, and does not place a step `confirm i` after a step `early i`. Therefore
`joint_carry_sec`, `joint_last_bad`, `joint_made` and `joint_made_bad` apply to the strategy
`recordX N A`. That this strategy is "`A` with memory", and not a different strategy, holds when
the bookkeeping number `N` is at least the bound `r` on deliveries (`joint_free`; in
`joint_made` this is `N = R` and the condition `r ≤ R`): for a smaller `N` a record may fall
under the number of an existing piece. -/
theorem recordX_admissible (N j : Nat) {e r q : Nat} (A : XPlan d v w c m e r q)
    (inc : A.Incomplete) (sk : A.SkipsFrom j) (res : A.Reserved N) (tm : XTame A) :
    (recordX N A).Incomplete ∧ (recordX N A).SkipsFrom j ∧ (recordX N A).Reserved N ∧
      XTame (recordX N A) :=
  ⟨recordX_incomplete N A inc, fun i hi => recordX_skips N i A (sk i hi),
    recordX_reserved N A res, recordX_tame N A tm⟩

end Memory

/-! ## Check of the definitions on small parameters -/

section Small

/-- The edit for the examples: a replacement of the packet on that one of the three routes that
the rule `Routes.bitRule` did not read. It reads the second route, then the first if zero was
read, otherwise the third. -/
def unreadEdits : Seen (((0 + 0) + 1) + (0 + 0)) 0 → Tape (Edit (((0 + 0) + 1) + (0 + 0))) 3
  | (x, _) :: _ =>
    if x = 0 then .cons (.shift 0) (.cons (.shift 0) (.cons (.overwrite 1) .nil))
    else .cons (.overwrite 1) (.cons (.shift 0) (.cons (.shift 0) .nil))
  | [] => .cons (.shift 0) (.cons (.shift 0) (.cons (.shift 0) .nil))

/-- Three extensions in one play. Three routes, two are read, the second chosen from the first
packet read. On delivery the packet on an unread route is replaced - which one exactly depends
on what was read; Bob accepts the attempt (there is no tag in the example), and the adversary
assigns nothing to Alice. Later it brings her the sum of the two packets read. -/
def jointRun : XPlan 0 0 0 1 2 1 1 1 :=
  .start 0 2 bitRule
    (fun vals => .land 0 (unreadEdits vals)
      (.cons (.shift 0) (.cons (.shift 0) (.cons (.shift 0) .nil))) (fun _ _ => none)
      (fun _ _ => .early 0 (guessBits vals) .done) .done) .done

/-- The same play, but the packet is replaced on a route that is always read. There is no
replacement on an unread route: the adversary knows Alice's string, and the step `early` for
such an attempt is "brought another string", there is no comparison. -/
def jointSeen : XPlan 0 0 0 1 2 1 1 1 :=
  .start 0 2 bitRule
    (fun vals => .land 0 (.cons (.shift 0) (.cons (.overwrite 1) (.cons (.shift 0) .nil)))
      (.cons (.shift 0) (.cons (.shift 0) (.cons (.shift 0) .nil))) (fun _ _ => none)
      (fun _ _ => .early 0 (guessBits vals) .done) .done) .done

/-- The same play as `jointSeen`, but after delivery the adversary brings Alice her string by
a `confirm` step. On delivery it assigned nothing to her. -/
def jointKnown : XPlan 0 0 0 1 2 1 1 1 :=
  .start 0 2 bitRule
    (fun _ => .land 0 (.cons (.shift 0) (.cons (.overwrite 1) (.cons (.shift 0) .nil)))
      (.cons (.shift 0) (.cons (.shift 0) (.cons (.shift 0) .nil))) (fun _ _ => none)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The leaf payoff of the examples: whether Alice's ledger has at least one wait. -/
def waitL : LeafPay 0 0 0 1 2 := fun _ s _ _ _ _ _ => if s.alice.pend.isEmpty then 0 else 1

/-- The leaf payoff of the examples: whether Alice has been issued the key of piece number 0. It
does not read wait marks. -/
def keyL : LeafPay 0 0 0 1 2 := fun _ s _ _ _ _ _ => if holdsA s 0 then 1 else 0

/-- A strategy that reads all three routes: the boundary of the condition `XPlan.Incomplete`.
The type `XPlan` does not forbid such reading; the condition of the theorems about sessions
does. -/
def readAll : XPlan 0 0 0 1 2 1 1 1 := .start 0 3 bitRule (fun _ => .done) .done

theorem readAll_not_incomplete : ¬ readAll.Incomplete := fun hh =>
  absurd hh.1 (by decide)

theorem jointRun_admissible : jointRun.Incomplete ∧ XTame jointRun :=
  ⟨⟨Nat.le_refl 2, fun _ => ⟨fun _ _ => trivial, trivial⟩, trivial⟩,
    ⟨fun _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩

/-- The definitions are not empty, and examples on the boundaries. Three routes (`m = 2`),
packets and the confirmation string of one bit, no tag, one shared mask at the start; there are
8 variants of sending. The nine lines of the statement go in this order.

* `jointRun` in the joint game: a matching late answer in 4 variants out of 8 - as by guessing:
  the adversary did not see the unread packet.
* The same count for the ordinary strategy `tr jointRun` in the game `Known.veilK` and for the
  strategy `echoFix noTab (tr jointRun)` in the game `LateAcc.veilA`: examples for
  `joint_exact` and `joint_game`. Two lines.
* With recording of what was read (`recordX`) the count is the same: 4.
* `jointSeen`: there is no replacement on an unread route, there is no late comparison, the
  count is 0.
* The payoff "the ledger has a wait" on the play `jointRun`: in the joint game there is no wait
  in any variant (in four the late answer matched and the count went to the payoff after a
  match, in four it did not match and the wait was cleared); in the game `LateAcc.veilA` it
  remained in those four. A payoff that reads wait marks distinguishes the games: the condition
  `Settle.BlindL` is essential. Two lines.
* `jointKnown`, payoff "Alice has been issued the key": in the joint game the key is issued in
  all 8 variants - the adversary knows Alice's string and brings it, having assigned nothing on
  delivery. The same ordinary strategy `tr jointKnown` in the game `Settle.veilF` yields no key
  in any variant. Two lines. -/
theorem joint_counts :
    veilJ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] jointRun [(some 0, some 0)] (fun _ => none) [] [] [] = 4 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] (tr jointRun) [(some 0, some 0)] (fun _ => none) [] [] []
        = 4 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] (echoFix noTab (tr jointRun)) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 4 ∧
      veilJ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] (recordX 5 jointRun) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 4 ∧
      veilJ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) zeroLeaf noCont (lateAll 1) () (init 1) [] [] []
        Watch.start State.start [] jointSeen [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilJ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) waitL noCont noCont () (init 1) [] [] []
        Watch.start State.start [] jointRun [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) waitL noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (echoFix noTab (tr jointRun)) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 4 ∧
      veilJ (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) keyL noCont noCont () (init 1) [] [] []
        Watch.start State.start [] jointKnown [(some 0, some 0)] (fun _ => none) [] [] [] = 8 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (streamText []) keyL noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (tr jointKnown) [(some 0, some 0)] (fun _ => none) [] [] []
        = 0 := by
  decide

end Small

/-! ## Recording what was read changes nothing in the joint game -/

section Free

variable {K : Type} {d v w c m : Nat}

/-- Recording what was read changes nothing in the joint game. Let the rule for choosing a block
`txt`, the leaf payoff `Lf`, the continuation after a stop `Cf` and the payoff after a matching
late answer `Mf` not read the records of deliveries under numbers from `N + 2`: on states that
differ only in such records they are equal (`Recall.QuietText`, `Recall.QuietLeaf`,
`Recall.Quiet`); `Cf` and `Mf` moreover do not read the rest of the strategy. Then the count of
the joint game of the strategy `recordX N A` equals the count of the joint game of the strategy
`A`. The statement is broader: the games start from two states `st`, `st'` that differ only in
such records (`Recall.Same`).

The last condition, `st.cells.length + r ≤ N`: there will never be more than `N` pieces in the
game, so a record does not fall under the number of an existing piece. At the start of the game
there are no pieces, and `r ≤ N` suffices (`joint_free`). -/
theorem recordX_free (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (N : Nat) (hT : Recall.QuietText N txt)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : Recall.QuietLeaf N Lf) (hC : Recall.Quiet N Cf) (hM : Recall.Quiet N Mf) (k : K) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st st' : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c),
      Recall.Same N st st' → st.cells.length + r ≤ N →
      veilJ hash h txt Lf Cf Mf k s mm air lost g st hist (recordX N A) pool fl pa mu pb =
        veilJ hash h txt Lf Cf Mf k s mm air lost g st' hist A pool fl pa mu pb
  | _, _, _, .done, s, _, air, lost, g, st, st', hist, _, _, _, _, _, hS, _ =>
    hL _ s air lost g st st' hist hS
  | _, _, _, .send n j next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    rw [hT j s st st' hS]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (recordX_free hash h txt N hT Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st st'
        hist pool fl pa mu pb hS hc)
    have ss := Recall.same_send N h n x st st' hS
    have ln : (stepSend h n x st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    split
    · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k (next (0, 0)) s mm air lost g st
        st' hist pool fl pa mu pb hS hc
    · rw [ss.1]
      exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k _ s mm air lost g _ _ hist pool fl
        pa mu pb ss.2 (by rw [ln]; exact hc)
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    have ss := Recall.same_check N h n p st st' hS
    have ln : (stepCheck h n p st).2.cells.length = st.cells.length := modifyAt_length _ _ _ _
    rw [ss.1, ss.2.1]
    exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k _ s mm air lost g _ _ _ pool fl pa
      mu pb ss.2.2 (by rw [ln]; exact hc)
  | _, _, _, .start i n rule next refused, s, mm, air, lost, g, st, st', hist, pool, fl, pa,
      mu, pb, hS, hc => by
    simp only [recordX, veilJ]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      have nb := check_beyond h
        (N + 2 + seenCode (reads n rule P (split (tag (hash k) a (combine P)) sm)))
        (0, 0) st (by omega)
      rw [nb.2.1, nb.2.2]
      exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k _ s mm (i :: air) lost g _ st'
        hist _ _ pa _ pb ⟨hS.1, hS.2.1, (Recall.unmark_note N _ _ _ _).trans hS.2.2⟩ hc
    · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k refused s mm air lost g st st'
        hist pool fl pa mu pb hS hc
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, st', hist, pool,
      fl, pa, mu, pb, hS, hc => by
    simp only [recordX, veilJ]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k _ _ _ _ _ _ _ _ hist _ _ _ _ _
        (Recall.same_grow N st st' _ _ _ _ _ hS)
        (by
          show (st.cells ++ [_]).length + _ ≤ N
          rw [List.length_append, List.length_singleton]
          omega)
    · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k absent s mm air lost g st st'
        hist pool fl pa mu pb hS hc
  | _, _, _, .early i z next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st st'
          hist pool fl pa mu pb hS hc)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st st' hist _ _ pool fl hS
      · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next s mm air (i :: lost) g st
          st' hist pool fl pa mu pb hS hc
    · refine feed_same _ _ _ _ _ (fun y => ?_) ?_
      · split
        · exact hM _ _ _ (.early i z) k s mm air lost g st st' hist _ _ pool fl hS
        · refine feed_same _ _ _ _ _ (fun x => ?_)
            (recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st' hist
              pool fl pa mu _ hS hc)
          split
          · exact hM _ _ _ (.early i z) k s mm air lost g st st' hist _ _ pool fl hS
          · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st'
              hist pool fl _ mu _ hS hc
      · refine feed_same _ _ _ _ _ (fun x => ?_)
          (recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st' hist
            pool fl pa mu pb hS hc)
        split
        · exact hM _ _ _ (.early i z) k s mm air lost g st st' hist _ _ pool fl hS
        · exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st'
            hist pool fl _ mu pb hS hc
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    rw [hS.1]
    exact feed_same _ _ _ _ _
      (fun ok => recordX_free hash h txt N hT Lf Cf Mf hL hC hM k _ _ mm air lost _ st st' hist
        pool fl pa mu pb hS hc)
      (recordX_free hash h txt N hT Lf Cf Mf hL hC hM k (next false) s mm air lost g st st'
        hist pool fl pa mu pb hS hc)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air air g st st' hist pool
      fl [] mu [] hS hc
  | _, _, _, .restartB next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb, hS,
      hc => by
    simp only [recordX, veilJ]
    exact recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st' hist
      pool fl pa mu pb hS hc
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, st', hist, pool, fl, pa, mu, pb,
      hS, hc => by
    simp only [recordX, veilJ]
    exact solo_same _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st st' hist _ _ pool fl hS)
      (fun rest => recordX_free hash h txt N hT Lf Cf Mf hL hC hM k next _ mm air lost g st st'
        hist rest fl pa mu pb hS (by omega))

/-- From the start: the count of the joint game of a strategy with recording of what was read
equals the count of the joint game of the original strategy, if the rule for choosing a block
and the payoffs do not read the records, and the bookkeeping number `N` is at least the bound
`r` on deliveries. -/
theorem joint_free (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (N : Nat) (hT : Recall.QuietText N txt)
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m)
    (hL : Recall.QuietLeaf N Lf) (hC : Recall.Quiet N Cf) (hM : Recall.Quiet N Mf) (k : K)
    (p : Nat) {e r q : Nat} (A : XPlan d v w c m e r q) (hr : r ≤ N) (pool : List (MCell w)) :
    jointGame hash h txt Lf Cf Mf k p (recordX N A) pool =
      jointGame hash h txt Lf Cf Mf k p A pool :=
  recordX_free hash h txt N hT Lf Cf Mf hL hC hM k A (init p) [] [] [] Watch.start
    State.start State.start [] pool (fun _ => none) [] [] [] ⟨rfl, rfl, rfl⟩
    (by show 0 + r ≤ N; omega)

end Free

end Joint
end Retry
