import Routes
import Settle

set_option autoImplicit false

/-!
# The sender's string that the adversary knows: it need not be named at delivery

This module closes one gap between the game and the device in the late answer after an accepted
attempt (`Settle.lean`, `LateAcc.lean`): an adversary that knows Alice's string is not obliged
to name it at delivery. The remaining gaps are listed at the end.

## What was wrong

The sending device waits for a confirmation string and compares it with its own, taking the
first string that reached it, whenever that string arrived. In the games before this module the
adversary named Alice's string by the rule `echo` at the moment the attempt was delivered to
Bob, and the step `confirm` later brought exactly that string. So an adversary that knows
Alice's string, but kept silent at delivery or named a different string, could no longer bring
her her own string: the later step `early i z` did not compare strings for such an attempt.

The adversary knows Alice's string if Bob accepted the attempt and on no unread route is the
packet replaced: Alice's string is Bob's string with a correction that is computed from what
was read in flight and from the edits (`LateAcc.known_conf`, `Settle.known_echo`). The converse
statement, that in the remaining cases he does not know it, is not among the lemmas: for those
cases there are bounds on the number of matched late answers (`Late.late_hit_init`,
`LateAcc.acc_hit_init`).

## What is done

The game `veilK`. The strategies and steps are those of `Settle.veilF`. There is one
difference: in the delivery step, the rule `fixF` stands in place of the strategy's rule
`echo`. If Bob accepted the attempt and on no unread route is the packet replaced, the game
itself records Alice's own string for her, whatever the strategy named. The adversary then has
three actions, as the line in front of the device does, and chooses among them at any time:
the step `confirm i` brings her string and Alice issues the key; the step `early i z` brings a
different string and the wait is cleared; without a step Alice keeps waiting. In all other
cases the game runs as `Settle.veilF`.

* `known_exact`: the count of the game `veilK` for a strategy `P` equals the count of the game
  `Settle.veilF` for the strategy `echoFix tab P`, in which the adversary himself names
  Alice's string at delivery wherever he knows it. The equality is exact, for every hash key
  and every supply of masks, from any state. Conditions: the translation table agrees with the
  attempts in flight (`Tied`; at the start of the game it does); the continuation after a
  stop and the payoff after a matched late answer do not read the rest of the strategy or the
  attempts in flight (`Routes.Flat`).
* `known_game`: from the start, the count of the game `veilK` equals the count of
  `LateAcc.accGame` for the strategy `echoFix noTab P`. Conditions: the strategy does not place
  a step `confirm i` after a step `early i` (`Settle.Tame`); the block-choice rule and the
  three payoffs do not read Alice's wait marks (`Settle.BlindT`, `BlindL`, `BlindC`);
  `Routes.Flat`. Under these conditions every bound for `accGame` that holds for the strategy
  `echoFix noTab P` holds for `veilK` (`known_tilt`, `known_bound`); the translation changes
  neither the number of steps nor the indices of the strategy.
* `known_carry_sec`, `known_last_bad`: the last session, with the numbers of
  `LateAcc.acc_carry_sec` and `acc_last_bad`: `19r + 3q + 4 · (p + 3r)` and
  `11r + 2q + 2 · (p + 3r)`.
* `echoFix_incomplete`, `echoFix_noConfirm`, `echoFix_tame`, `echoFix_reserved`,
  `echoFix_skips`, `echoFix_skipsFrom`, `echoFix_annotate`: the translation preserves the
  conditions on the strategy that the bounds require, and commutes with the marking
  `Transfer.annotate`.
* `known_counts`, `known_edges`: examples with small parameters: what brings the key in the new
  game and what does not, how it differs from `Settle.veilF`, and the boundaries of the
  conditions.

The bounds for a session with a rollover are written out in `Joint.lean` only for the common
game `veilJ`, whose strategies are `Routes.XPlan`. For the game `veilK` with ordinary
strategies they are not here: there is no lemma that writes an ordinary strategy as an `XPlan`
strategy, and the application of `LateAcc.acc_made` through `known_game` and the translation
lemmas is not written out.

## What is not here

* When Bob rejected the attempt, or a packet is replaced on an unread route, the game has not
  changed. A string that the adversary brings later is compared only if the rule `echo` was
  silent at delivery. A strategy that named a string at delivery but brings a different one by
  the step `early` gets no comparison. The line in front of the device has no such behavior: a
  string that was named but not brought did not reach the device, and the same behavior is
  described by the strategy "silent at delivery, then the step `early`". This is an argument
  about the model; there is no theorem for it.
* For an attempt whose string the adversary knows, the step `early i z` clears the wait for any
  `z`: the value `z` is not read, even if it equals Alice's string (an example is in
  `known_counts`). For the device such a string would have issued the key; in the game,
  bringing Alice's string is the step `confirm`.
* Alice's piece in the data game, the mark "string matched" in the log, and Alice's new masks
  in the supply, for an attempt whose string the adversary knows and which Alice is still
  waiting for, appear at delivery whether he brings the string later or not; the ledger does
  not allow using them before the key is issued. Verdicts that read the state of the data game
  see this piece even before the key is issued.
* Therefore a single move of the game `Settle.veilF` is not expressed here. There an adversary
  that knew the string could name a wrong one at delivery: then Alice had no piece, no mark
  "yes" and no new masks. Here the nearest move is the step `early`: the ledger is the same,
  but the state of the data game is different. The adversary of the game `veilK` is not
  exactly an extension of the adversary of the game `veilF` for payoffs that read the state of
  the data game; the theorems of `Settle.lean` for the game `veilF` remain in force alongside
  these.
* The gaps between the game `Settle.veilF` and the device that `Settle.lean` names remain: the
  condition `Settle.Tame`, and the waiting for attempts lost in flight.
* This module has no bounds for payoffs that read Alice's wait marks. They were obtained later,
  in `Mark.lean` (`wait_known_carry_sec`, `wait_known_last_bad`).
-/

namespace Retry
namespace Known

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

/-! ## A game in which the knowledge of the string need not be assigned -/

section Game

variable {K : Type} {d v w c m : Nat}

/-- The reply rule that the game puts at delivery in place of the strategy's rule `echo`. If
Bob accepted the attempt and on no unread route is the packet replaced, the adversary knows
Alice's string: it is Bob's string with a correction from what was read in flight and from the
edits (`LateAcc.known_conf`). Exactly that string is then assigned, whatever the rule `echo`
says. In all other cases the strategy's rule `echo` applies. -/
def fixEcho (taps : Tape Bool (m+1))
    (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) :
    Bool → Option (BitVec c) → Option (BitVec c) :=
  fun acc rp =>
    if acc && !swapped taps edits then
      rightEcho (confOf (d := d) (v := v) (outOf (drift ko edits))) acc rp
    else echo acc rp

/-- The same rule for an attempt in flight: the marks of the routes read and what was read are
taken from the attempt itself. -/
def fixF (f : VFlight (((d + v) + c) + (w + w)) w m)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) :
    Bool → Option (BitVec c) → Option (BitVec c) :=
  fixEcho (d := d) (v := v) f.taps (observe f.taps f.packets) edits echo

/-- The game in which an adversary that knows Alice's string need not assign it at delivery.
The steps and strategies are those of `Settle.veilF`; there is one difference, in the delivery
step: the strategy's rule `echo` is replaced by the rule `fixF`. If Bob accepted the attempt,
on no unread route is the packet replaced, and Alice is still waiting for the attempt, then
Alice's own string is recorded for her, whatever the strategy assigned. For such an attempt the
three actions of the adversary are three kinds of steps, and he chooses among them at any time:

* the step `confirm i`: he brings Alice her string, and she issues the key;
* the step `early i z`: he brings a string different from Alice's, and the wait is cleared.
  The value `z` is not used in this step: a late matched string is the step `confirm`;
* no step: Alice keeps waiting.

In all other cases (Bob rejected the attempt, a packet is replaced on an unread route, Alice
no longer waits for the attempt) the game runs exactly as `Settle.veilF`. In the first two the
rule `fixF` does not apply, and a late string is compared if the adversary was silent at
delivery; in the third nothing is brought to Alice.

What the definition does not give. Alice's piece in the data game, the mark "string matched"
in the log, and Alice's new masks in the supply, for an attempt whose string the adversary
knows and which Alice is still waiting for, appear at delivery whether he brings the string
later or not: the ledger does not allow using them before the key is issued. Verdicts that
read the state of the data game see this piece even when Alice has not issued the key. The
strategy cannot name a wrong string for such an attempt at delivery, so that the piece and the
mark are absent as in `Settle.veilF`: the nearest move is the step `early`, after which the
ledger is the same and the state of the data game is different. -/
def veilK {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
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
          veilK hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb
        else
          veilK hash h txt Lf Cf Mf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl pa mu pb)
      (veilK hash h txt Lf Cf Mf k s mm air lost g st hist (next (0, 0)) pool fl pa mu pb)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl, pa, mu, pb =>
    veilK hash h txt Lf Cf Mf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .start i taps next refused, pool, fl, pa, mu, pb =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilK hash h txt Lf Cf Mf k s mm (i :: air) lost g st hist
              (next (observe taps P) (observe taps (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)) pa
              (without i mu) pb)
        0
    else veilK hash h txt Lf Cf Mf k s mm air lost g st hist refused pool fl pa mu pb
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl,
      pa, mu, pb =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilK hash h txt Lf Cf Mf k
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
    else veilK hash h txt Lf Cf Mf k s mm air lost g st hist absent pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl, pa, mu, pb =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist next pool fl
          else veilK hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
        (veilK hash h txt Lf Cf Mf k s mm air (i :: lost) g st hist next pool fl pa mu pb)
    else
      feed (paFind i pb)
        (fun y => if z = y then Mf e (.early i z) k s mm air lost g st hist next pool fl
          else feed (paFind i pa)
            (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
              else veilK hash h txt Lf Cf Mf k (step s (.confirm i false))
                mm air lost g st hist next pool fl
                (paDrop i pa) mu (paDrop i pb))
            (veilK hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl pa mu
              (paDrop i pb)))
        (feed (paFind i pa)
          (fun x => if z = x then Mf e (.early i z) k s mm air lost g st hist next pool fl
            else veilK hash h txt Lf Cf Mf k (step s (.confirm i false))
              mm air lost g st hist next pool fl
              (paDrop i pa) mu pb)
          (veilK hash h txt Lf Cf Mf k (step s (.confirm i false))
            mm air lost g st hist next pool fl pa mu pb))
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl, pa, mu, pb =>
    feed (memoFind i mm)
      (fun ok => veilK hash h txt Lf Cf Mf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl pa mu pb)
      (veilK hash h txt Lf Cf Mf k s mm air lost g st hist (next false) pool fl pa mu pb)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl, _, mu, _ =>
    veilK hash h txt Lf Cf Mf k (step s .restartA) mm air air g st hist next pool fl [] mu []
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl, pa, mu, pb =>
    veilK hash h txt Lf Cf Mf k (step s .restartB) mm air lost g st hist next pool fl pa mu pb
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl, pa, mu, pb =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest =>
        veilK hash h txt Lf Cf Mf k (step s (.stray i)) mm air lost g st hist next rest fl pa mu pb)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The translation table: for an attempt in flight under mask `i`, the marks of the routes
read and what was read on them. -/
abbrev KTab (L m : Nat) : Type :=
  Nat → Option (Tape Bool (m+1) × Tape (Option (BitVec L)) (m+1))

/-- The reply rule of the translation: for an entry of the table, the rule `fixEcho`; without
an entry, the strategy's rule. -/
def tabEcho (o : Option (Tape Bool (m+1) × Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1)))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) :
    Bool → Option (BitVec c) → Option (BitVec c) :=
  match o with
  | some (taps, ko) => fixEcho (d := d) (v := v) taps ko edits echo
  | none => echo

/-- The translation of a strategy of the game `veilK` into a strategy of the game
`Settle.veilF`. Only the rules `echo` of the delivery steps change: the adversary himself
assigns Alice her string wherever he knows it. To this end, at the sending step the marks of
the routes read and what was read are entered into the table, and at the delivery step the
rule `echo` is replaced by the rule `fixEcho` with these data. The number of steps, their
order and the indices of the strategy do not change. -/
def echoFix : {e r q : Nat} → KTab (((d + v) + c) + (w + w)) m → VPlan d v w c m e r q →
    VPlan d v w c m e r q
  | _, _, _, _, .done => .done
  | _, _, _, tab, .send n j next => .send n j (fun p => echoFix tab (next p))
  | _, _, _, tab, .deliver n p next => .deliver n p (fun ok => echoFix tab (next ok))
  | _, _, _, tab, .start i taps next refused =>
    .start i taps (fun ko to => echoFix (Defer.upd tab i (some (taps, ko))) (next ko to))
      (echoFix tab refused)
  | _, _, _, tab, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits (tabEcho (d := d) (v := v) (tab i) edits echo)
      (fun acc rp => echoFix (Defer.upd tab i none) (next acc rp)) (echoFix tab absent)
  | _, _, _, tab, .early i z next => .early i z (echoFix tab next)
  | _, _, _, tab, .confirm i next => .confirm i (fun b => echoFix tab (next b))
  | _, _, _, tab, .restartA next => .restartA (echoFix tab next)
  | _, _, _, tab, .restartB next => .restartB (echoFix tab next)
  | _, _, _, tab, .solo i key tg next => .solo i key tg (echoFix tab next)

/-- The table agrees with the attempts in flight: for each of them, its marks of the routes
read and what was read on them are recorded. -/
def Tied (tab : KTab (((d + v) + c) + (w + w)) m)
    (fl : VFlights (((d + v) + c) + (w + w)) w m) : Prop :=
  ∀ i f, fl i = some f → tab i = some (f.taps, observe f.taps f.packets)

theorem tied_none (tab : KTab (((d + v) + c) + (w + w)) m) :
    Tied (w := w) tab (fun _ => none) := fun _ _ hh => nomatch hh

theorem tied_start (tab : KTab (((d + v) + c) + (w + w)) m)
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (ti : Tied tab fl) (i : Nat)
    (f : VFlight (((d + v) + c) + (w + w)) w m) :
    Tied (Defer.upd tab i (some (f.taps, observe f.taps f.packets)))
      (Defer.upd fl i (some f)) := by
  intro j f' hj
  by_cases e : j = i
  · rw [e, Defer.upd_same] at hj
    rw [e, Defer.upd_same, ← Option.some.inj hj]
  · rw [Defer.upd_other _ _ _ _ e] at hj
    rw [Defer.upd_other _ _ _ _ e]
    exact ti j f' hj

theorem tied_land (tab : KTab (((d + v) + c) + (w + w)) m)
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (ti : Tied tab fl) (i : Nat) :
    Tied (Defer.upd tab i none) (Defer.upd fl i none) := by
  intro j f' hj
  by_cases e : j = i
  · rw [e, Defer.upd_same] at hj
    exact nomatch hj
  · rw [Defer.upd_other _ _ _ _ e] at hj
    rw [Defer.upd_other _ _ _ _ e]
    exact ti j f' hj

/-- The main equality. The count of the game `veilK` equals the count of the game
`Settle.veilF` for the strategy `echoFix tab P`, in which the adversary himself assigns Alice
her string wherever he knows it, for every hash key and every supply of masks, from any state.
Conditions: the table agrees with the attempts in flight (`Tied`); the continuation after a
stop and the payoff after a matched late answer do not read the rest of the strategy or the
attempts in flight (`Routes.Flat`). -/
theorem known_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (tab : KTab (((d + v) + c) + (w + w)) m)
      (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m) (pa : Pending c) (mu : List Nat)
      (pb : Pending c), Tied tab fl →
      veilK hash h txt Lf Cf Mf k s mm air lost g st hist P pool fl pa mu pb =
        veilF hash h txt Lf Cf Mf k s mm air lost g st hist (echoFix tab P) pool fl pa mu pb
  | _, _, _, .done, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    refine feed_same _ _ _ _ _ (fun x => ?_)
      (known_exact hash h txt Lf Cf Mf hF hM k (next (0, 0)) tab s mm air lost g st hist pool fl
        pa mu pb ti)
    split
    · exact known_exact hash h txt Lf Cf Mf hF hM k (next (0, 0)) tab s mm air lost g st hist
        pool fl pa mu pb ti
    · exact known_exact hash h txt Lf Cf Mf hF hM k _ tab s mm air lost g _ hist pool fl pa mu
        pb ti
  | _, _, _, .deliver n p next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb,
      ti => by
    simp only [veilK, echoFix, veilF]
    exact known_exact hash h txt Lf Cf Mf hF hM k _ tab s mm air lost g _ _ pool fl pa mu pb ti
  | _, _, _, .start i taps next refused, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu,
      pb, ti => by
    simp only [veilK, echoFix, veilF]
    split
    · refine feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact known_exact hash h txt Lf Cf Mf hF hM k _ _ s mm (i :: air) lost g st hist _ _ pa _
        pb (tied_start tab fl ti i ⟨a, taps, P, split (tag (hash k) a (combine P)) sm⟩)
    · exact known_exact hash h txt Lf Cf Mf hF hM k refused tab s mm air lost g st hist pool fl
        pa mu pb ti
  | _, _, _, .land i edits tagEdits echo next absent, tab, s, mm, air, lost, g, st, hist, pool,
      fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    split
    · cases hfl : fl i with
      | none => rfl
      | some f =>
        simp only [feed]
        rw [ti i f hfl]
        simp only [tabEcho, fixF]
        exact known_exact hash h txt Lf Cf Mf hF hM k _ _ _ _ _ _ _ _ hist _ _ _ _ _
          (tied_land tab fl ti i)
    · exact known_exact hash h txt Lf Cf Mf hF hM k absent tab s mm air lost g st hist pool fl
        pa mu pb ti
  | _, _, _, .early i z next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    split
    · refine feed_same _ _ _ _ _ (fun f => ?_)
        (known_exact hash h txt Lf Cf Mf hF hM k next tab s mm air (i :: lost) g st hist pool fl
          pa mu pb ti)
      split
      · exact hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _
      · exact known_exact hash h txt Lf Cf Mf hF hM k next tab s mm air (i :: lost) g st hist
          pool fl pa mu pb ti
    · refine feed_same _ _ _ _ _ (fun y => ?_) ?_
      · split
        · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · refine feed_same _ _ _ _ _ (fun x => ?_)
            (known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist pool fl pa
              mu _ ti)
          split
          · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
          · exact known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist pool
              fl _ mu _ ti
      · refine feed_same _ _ _ _ _ (fun x => ?_)
          (known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist pool fl pa
            mu pb ti)
        split
        · exact hM _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist pool fl
            _ mu pb ti
  | _, _, _, .confirm i next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    exact feed_same _ _ _ _ _
      (fun ok => known_exact hash h txt Lf Cf Mf hF hM k _ tab _ mm air lost _ st hist pool fl
        pa mu pb ti)
      (known_exact hash h txt Lf Cf Mf hF hM k (next false) tab s mm air lost g st hist pool fl
        pa mu pb ti)
  | _, _, _, .restartA next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    exact known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air air g st hist pool fl [] mu
      [] ti
  | _, _, _, .restartB next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb, ti => by
    simp only [veilK, echoFix, veilF]
    exact known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist pool fl pa mu
      pb ti
  | _, _, _, .solo i key tg next, tab, s, mm, air, lost, g, st, hist, pool, fl, pa, mu, pb,
      ti => by
    simp only [veilK, echoFix, veilF]
    exact solo_same _ _ _ _ _ _ _ _ _
      (hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _)
      (fun rest => known_exact hash h txt Lf Cf Mf hF hM k next tab _ mm air lost g st hist rest
        fl pa mu pb ti)

end Game

/-! ## What the rule `fixEcho` does -/

section Rule

variable {d v w c m : Nat}

/-- Bob accepted the attempt and on no unread route is the packet replaced: the strategy's rule
is not read, Bob's string with a correction is assigned. -/
theorem fixEcho_known (taps : Tape Bool (m+1))
    (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) (rp : Option (BitVec c))
    (hs : swapped taps edits = false) :
    fixEcho (d := d) (v := v) taps ko edits echo true rp =
      rightEcho (confOf (d := d) (v := v) (outOf (drift ko edits))) true rp := by
  simp only [fixEcho, hs]
  rfl

/-- Bob rejected the attempt: the strategy's rule applies. -/
theorem fixEcho_refused (taps : Tape Bool (m+1))
    (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) (rp : Option (BitVec c)) :
    fixEcho (d := d) (v := v) taps ko edits echo false rp = echo false rp := rfl

/-- On an unread route the packet is replaced: the strategy's rule applies. -/
theorem fixEcho_swapped (taps : Tape Bool (m+1))
    (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c)) (acc : Bool) (rp : Option (BitVec c))
    (hs : swapped taps edits = true) :
    fixEcho (d := d) (v := v) taps ko edits echo acc rp = echo acc rp := by
  simp only [fixEcho, hs]
  cases acc <;> rfl

/-- In the game `veilK`, at delivery of an attempt that Bob accepted without a replacement on an
unread route and that Alice is still waiting for, the mark "string matched" equals "yes" for
any rule `echo` of the strategy. -/
theorem fixF_ack (f : VFlight (((d + v) + c) + (w + w)) w m)
    (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
    (echo : Bool → Option (BitVec c) → Option (BitVec c))
    (hs : swapped f.taps edits = false) :
    vAck (d := d) (v := v) false (fixF f edits echo) true (outOf (combine f.packets))
      (outOf (combine (deliver edits f.packets))) = true := by
  have e : fixF (d := d) (v := v) f edits echo true =
      rightEcho (confOf (d := d) (v := v)
        (outOf (drift (observe f.taps f.packets) edits))) true :=
    funext (fun rp => fixEcho_known f.taps (observe f.taps f.packets) edits echo rp hs)
  have k := known_echo (d := d) (v := v) f.taps edits f.packets hs
  unfold vAck vEcho at k ⊢
  simp only [Bool.false_eq_true, ite_false] at k ⊢
  rw [e]
  exact k

end Rule

/-! ## The translation preserves the conditions on the strategy -/

section Kit

variable {d v w c m : Nat}

/-- The empty translation table: no attempts in flight. -/
def noTab : KTab (((d + v) + c) + (w + w)) m := fun _ => none

theorem echoFix_incomplete : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m), P.Incomplete → (echoFix tab P).Incomplete
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, tab, h => fun p => echoFix_incomplete (next p) tab (h p)
  | _, _, _, .deliver _ _ next, tab, h => fun ok => echoFix_incomplete (next ok) tab (h ok)
  | _, _, _, .start _ _ next refused, tab, h =>
    ⟨h.1, fun ko to => echoFix_incomplete (next ko to) _ (h.2.1 ko to),
      echoFix_incomplete refused tab h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, tab, h =>
    ⟨fun acc rp => echoFix_incomplete (next acc rp) _ (h.1 acc rp),
      echoFix_incomplete absent tab h.2⟩
  | _, _, _, .early _ _ next, tab, h => echoFix_incomplete next tab h
  | _, _, _, .confirm _ next, tab, h => fun b => echoFix_incomplete (next b) tab (h b)
  | _, _, _, .restartA next, tab, h => echoFix_incomplete next tab h
  | _, _, _, .restartB next, tab, h => echoFix_incomplete next tab h
  | _, _, _, .solo _ _ _ next, tab, h => echoFix_incomplete next tab h

theorem echoFix_noConfirm (x : Nat) : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m), NoConfirm x P → NoConfirm x (echoFix tab P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, tab, h => fun p => echoFix_noConfirm x (next p) tab (h p)
  | _, _, _, .deliver _ _ next, tab, h => fun ok => echoFix_noConfirm x (next ok) tab (h ok)
  | _, _, _, .start _ _ next refused, tab, h =>
    ⟨fun ko to => echoFix_noConfirm x (next ko to) _ (h.1 ko to),
      echoFix_noConfirm x refused tab h.2⟩
  | _, _, _, .land _ _ _ _ next absent, tab, h =>
    ⟨fun acc rp => echoFix_noConfirm x (next acc rp) _ (h.1 acc rp),
      echoFix_noConfirm x absent tab h.2⟩
  | _, _, _, .early _ _ next, tab, h => echoFix_noConfirm x next tab h
  | _, _, _, .confirm _ next, tab, h =>
    ⟨h.1, fun b => echoFix_noConfirm x (next b) tab (h.2 b)⟩
  | _, _, _, .restartA next, tab, h => echoFix_noConfirm x next tab h
  | _, _, _, .restartB next, tab, h => echoFix_noConfirm x next tab h
  | _, _, _, .solo _ _ _ next, tab, h => echoFix_noConfirm x next tab h

theorem echoFix_tame : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m), Tame P → Tame (echoFix tab P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, tab, h => fun p => echoFix_tame (next p) tab (h p)
  | _, _, _, .deliver _ _ next, tab, h => fun ok => echoFix_tame (next ok) tab (h ok)
  | _, _, _, .start _ _ next refused, tab, h =>
    ⟨fun ko to => echoFix_tame (next ko to) _ (h.1 ko to), echoFix_tame refused tab h.2⟩
  | _, _, _, .land _ _ _ _ next absent, tab, h =>
    ⟨fun acc rp => echoFix_tame (next acc rp) _ (h.1 acc rp), echoFix_tame absent tab h.2⟩
  | _, _, _, .early i _ next, tab, h =>
    ⟨echoFix_noConfirm i next tab h.1, echoFix_tame next tab h.2⟩
  | _, _, _, .confirm _ next, tab, h => fun b => echoFix_tame (next b) tab (h b)
  | _, _, _, .restartA next, tab, h => echoFix_tame next tab h
  | _, _, _, .restartB next, tab, h => echoFix_tame next tab h
  | _, _, _, .solo _ _ _ next, tab, h => echoFix_tame next tab h

theorem echoFix_reserved (N : Nat) : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m), Reserved N P → Reserved N (echoFix tab P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, tab, h => fun p => echoFix_reserved N (next p) tab (h p)
  | _, _, _, .deliver _ _ next, tab, h =>
    ⟨h.1, fun ok => echoFix_reserved N (next ok) tab (h.2 ok)⟩
  | _, _, _, .start _ _ next refused, tab, h =>
    ⟨fun ko to => echoFix_reserved N (next ko to) _ (h.1 ko to),
      echoFix_reserved N refused tab h.2⟩
  | _, _, _, .land _ _ _ _ next absent, tab, h =>
    ⟨fun acc rp => echoFix_reserved N (next acc rp) _ (h.1 acc rp),
      echoFix_reserved N absent tab h.2⟩
  | _, _, _, .early _ _ next, tab, h => echoFix_reserved N next tab h
  | _, _, _, .confirm _ next, tab, h => fun b => echoFix_reserved N (next b) tab (h b)
  | _, _, _, .restartA next, tab, h => echoFix_reserved N next tab h
  | _, _, _, .restartB next, tab, h => echoFix_reserved N next tab h
  | _, _, _, .solo _ _ _ next, tab, h => echoFix_reserved N next tab h

theorem echoFix_skips (j : Nat) : ∀ {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m), Skips j P → Skips j (echoFix tab P)
  | _, _, _, .done, _, _ => trivial
  | _, _, _, .send _ _ next, tab, h => ⟨h.1, fun p => echoFix_skips j (next p) tab (h.2 p)⟩
  | _, _, _, .deliver _ _ next, tab, h => fun ok => echoFix_skips j (next ok) tab (h ok)
  | _, _, _, .start _ _ next refused, tab, h =>
    ⟨fun ko to => echoFix_skips j (next ko to) _ (h.1 ko to), echoFix_skips j refused tab h.2⟩
  | _, _, _, .land _ _ _ _ next absent, tab, h =>
    ⟨fun acc rp => echoFix_skips j (next acc rp) _ (h.1 acc rp),
      echoFix_skips j absent tab h.2⟩
  | _, _, _, .early _ _ next, tab, h => echoFix_skips j next tab h
  | _, _, _, .confirm _ next, tab, h => fun b => echoFix_skips j (next b) tab (h b)
  | _, _, _, .restartA next, tab, h => echoFix_skips j next tab h
  | _, _, _, .restartB next, tab, h => echoFix_skips j next tab h
  | _, _, _, .solo _ _ _ next, tab, h => echoFix_skips j next tab h

theorem echoFix_skipsFrom (j : Nat) {e r q : Nat} (P : VPlan d v w c m e r q)
    (tab : KTab (((d + v) + c) + (w + w)) m) (h : SkipsFrom j P) :
    SkipsFrom j (echoFix tab P) :=
  fun i hi => echoFix_skips i P tab (h i hi)

/-- The translation and the marking `Transfer.annotate` commute: the marking adds steps
`deliver`, the translation changes only the rules `echo`. -/
theorem echoFix_annotate (N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (tab : KTab (((d + v) + c) + (w + w)) m),
      echoFix tab (annotate N tk P) = annotate N tk (echoFix tab P)
  | _, _, _, .done, _ => rfl
  | _, _, _, .send n j next, tab => by
    have ih : (fun p => echoFix tab (annotate N tk (next p))) =
        (fun p => annotate N tk (echoFix tab (next p))) :=
      funext (fun p => echoFix_annotate N tk (next p) tab)
    rw [annotate, echoFix, annotate]
    cases tk j with
    | true =>
      show VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => echoFix tab (annotate N tk (next p)))) =
        VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => annotate N tk (echoFix tab (next p))))
      rw [ih]
    | false =>
      show VPlan.send n j (fun p => echoFix tab (annotate N tk (next p))) =
        VPlan.send n j (fun p => annotate N tk (echoFix tab (next p)))
      rw [ih]
  | _, _, _, .deliver n p next, tab => by
    have ih : (fun ok => echoFix tab (annotate N tk (next ok))) =
        (fun ok => annotate N tk (echoFix tab (next ok))) :=
      funext (fun ok => echoFix_annotate N tk (next ok) tab)
    show VPlan.deliver n p (fun ok => echoFix tab (annotate N tk (next ok))) =
      VPlan.deliver n p (fun ok => annotate N tk (echoFix tab (next ok)))
    rw [ih]
  | _, _, _, .start i taps next refused, tab => by
    have ih : (fun (ko : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
          (to : Tape (Option (BitVec w)) (m+1)) =>
          echoFix (Defer.upd tab i (some (taps, ko))) (annotate N tk (next ko to))) =
        (fun ko to => annotate N tk (echoFix (Defer.upd tab i (some (taps, ko))) (next ko to))) :=
      funext (fun ko => funext (fun to => echoFix_annotate N tk (next ko to) _))
    show VPlan.start i taps
        (fun ko to => echoFix (Defer.upd tab i (some (taps, ko))) (annotate N tk (next ko to)))
        (echoFix tab (annotate N tk refused)) =
      VPlan.start i taps
        (fun ko to => annotate N tk (echoFix (Defer.upd tab i (some (taps, ko))) (next ko to)))
        (annotate N tk (echoFix tab refused))
    rw [ih, echoFix_annotate N tk refused tab]
  | _, _, _, .land i edits tagEdits echo next absent, tab => by
    have ih : (fun (acc : Bool) (rp : Option (BitVec c)) =>
          VPlan.deliver (d := d) (v := v) (w := w) (c := c) (m := m) N (slotWord i, 0)
            (fun _ => echoFix (Defer.upd tab i none) (annotate N tk (next acc rp)))) =
        (fun acc rp => VPlan.deliver N (slotWord i, 0)
            (fun _ => annotate N tk (echoFix (Defer.upd tab i none) (next acc rp)))) :=
      funext (fun acc => funext (fun rp => by rw [echoFix_annotate N tk (next acc rp) _]))
    show VPlan.land i edits tagEdits (tabEcho (d := d) (v := v) (tab i) edits echo)
        (fun acc rp => .deliver N (slotWord i, 0)
          (fun _ => echoFix (Defer.upd tab i none) (annotate N tk (next acc rp))))
        (echoFix tab (annotate N tk absent)) =
      VPlan.land i edits tagEdits (tabEcho (d := d) (v := v) (tab i) edits echo)
        (fun acc rp => .deliver N (slotWord i, 0)
          (fun _ => annotate N tk (echoFix (Defer.upd tab i none) (next acc rp))))
        (annotate N tk (echoFix tab absent))
    rw [ih, echoFix_annotate N tk absent tab]
  | _, _, _, .early i z next, tab => by
    show VPlan.early i z (echoFix tab (annotate N tk next)) =
      VPlan.early i z (annotate N tk (echoFix tab next))
    rw [echoFix_annotate N tk next tab]
  | _, _, _, .confirm i next, tab => by
    rw [annotate, echoFix, echoFix, annotate]
    refine congrArg (VPlan.confirm i) (funext (fun b => ?_))
    cases b with
    | false => exact echoFix_annotate N tk (next false) tab
    | true =>
      show VPlan.deliver N (slotWord i, 0) (fun _ => echoFix tab (annotate N tk (next true))) =
        VPlan.deliver N (slotWord i, 0) (fun _ => annotate N tk (echoFix tab (next true)))
      rw [echoFix_annotate N tk (next true) tab]
  | _, _, _, .restartA next, tab => by
    show VPlan.restartA (echoFix tab (annotate N tk next)) =
      VPlan.restartA (annotate N tk (echoFix tab next))
    rw [echoFix_annotate N tk next tab]
  | _, _, _, .restartB next, tab => by
    show VPlan.restartB (echoFix tab (annotate N tk next)) =
      VPlan.restartB (annotate N tk (echoFix tab next))
    rw [echoFix_annotate N tk next tab]
  | _, _, _, .solo i key tg next, tab => by
    show VPlan.solo i key tg (echoFix tab (annotate N tk next)) =
      VPlan.solo i key tg (annotate N tk (echoFix tab next))
    rw [echoFix_annotate N tk next tab]

end Kit

/-! ## The game from the start -/

section Start

variable {K : Type} {d v w c m : Nat}

/-- The game `veilK` from the start: `p` common masks, no attempts in flight and no waits. -/
def knownGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilK hash h txt Lf Cf Mf k (init p) [] [] [] Watch.start State.start [] P pool
    (fun _ => none) [] [] []

/-- From the start, the count of the game `veilK` equals the count of the game
`LateAcc.accGame` for the strategy `echoFix noTab P`, for every hash key and every supply of
masks. Conditions: the strategy does not place a step `confirm i` after a step `early i`
(`Settle.Tame`); the block-choice rule and the three payoffs do not read Alice's wait marks;
the continuation after a stop and the payoff after a matched late answer do not read the rest
of the strategy or the attempts in flight. -/
theorem known_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf Mf : Cont K d v w c m) (hF : Flat Cf) (hM : Flat Mf)
    (bt : BlindT txt) (bl : BlindL Lf) (bc : BlindC Cf) (bm : BlindC Mf) (k : K) (p : Nat)
    {e r q : Nat} (P : VPlan d v w c m e r q) (tm : Tame P) (pool : List (MCell w)) :
    knownGame hash h txt Lf Cf Mf k p P pool =
      accGame hash h txt Lf Cf Mf k p (echoFix noTab P) pool :=
  (known_exact hash h txt Lf Cf Mf hF hM k P noTab (init p) [] [] [] Watch.start State.start []
    pool (fun _ => none) [] [] [] (tied_none _)).trans
    (faith_game hash h txt Lf Cf Mf bt bl bc bm k p (echoFix noTab P) (echoFix_tame P noTab tm)
      pool)

end Start

/-! ## Checking the definitions on small parameters -/

section Small

/-- A deferred decision without an assignment at delivery. The channel in flight is not read,
the packet is shifted, Bob accepted the attempt (the hash of the example is constant). At
delivery the adversary assigns nothing to Alice. Then he either brings her her string by the
step `confirm` (`some true`), or makes the step `early` with the constant string `0`
(`some false`: for the game this means "brought a different string", the value is not read), or
brings nothing (`none`). -/
def mute (b : Option Bool) : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => match b with
        | some true => .confirm 0 (fun _ => .done)
        | some false => .early 0 0 .done
        | none => .done) .done) .done

/-- The same move, but at delivery the adversary assigned Alice the constant string `0`, and
then brings her own string by the step `confirm`. -/
def other : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => some 0)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The same move as `mute (some true)`, but the channel is read and the packet on it is
replaced. There is no replacement on an unread route: the adversary knows Alice's string. -/
def muteSeen : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons true .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The same move as `mute (some true)`, but the channel is not read and the packet is
replaced: the adversary does not know Alice's string. -/
def muteSwap : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.overwrite 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The definitions are non-empty, and examples at the boundaries. One channel, a confirmation
string of three bits, a constant hash, one common mask; 32 variants of sending; the payoff is
"Alice's key is issued". The nine lines of the statement come in this order.

* The game `veilK`, the adversary silent at delivery: bringing Alice's string, the key is
  issued in all 32 variants; the step `early` with the string `0`, or nothing, in none. In 4
  of the 32 variants the string `0` equals Alice's string (this number is in the line `other`
  for the game `veilF`), and the key is still not issued: for such an attempt the value of the
  step `early` is not read, whereas for the device such a string would have issued the key.
  Three lines.
* The same move "silent, then brings her string" in the game `Settle.veilF`: the key is issued
  in no variant, since there the string had to be assigned at delivery.
* The translation of this move in the game `Settle.veilF`: 32, an example for `known_exact`.
* `other`: a different string is assigned at delivery, then Alice's string is brought. In the
  game `veilK` the key is issued in all 32 variants; in the game `veilF`, in 4, where the
  assigned string happened to match. Two lines.
* `muteSeen`: the channel is read, the packet on it is replaced; the adversary knows Alice's
  string, and the key is issued in all 32 variants.
* `muteSwap`: the packet on an unread channel is replaced; the adversary does not know Alice's
  string, the step `confirm` brings nothing, and the key is issued in no variant. -/
theorem known_counts :
    veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (mute (some true)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (mute (some false)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (mute none) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (mute (some true)) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 0 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (echoFix noTab (mute (some true))) [(some 0, some 0)]
        (fun _ => none) [] [] [] = 32 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] other [(some 0, some 0)] (fun _ => none) [] [] [] = 32 ∧
      veilF (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] other [(some 0, some 0)] (fun _ => none) [] [] [] = 4 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteSeen [(some 0, some 0)] (fun _ => none) [] [] [] = 32 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteSwap [(some 0, some 0)] (fun _ => none) [] [] [] = 0 := by
  decide

/-- The same move as `mute (some true)`, but the tag share in flight is shifted: Bob rejects
the attempt. -/
def muteRefused : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 1) .nil) (fun _ _ => none)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The same move as `mute (some true)`, but Alice is restarted between the delivery and the
step `confirm`. -/
def muteRestart : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .restartA (.confirm 0 (fun _ => .done))) .done) .done

/-- Alice is restarted while the attempt is in flight; then the delivery and the step
`confirm`. -/
def muteLost : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .restartA (.land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil)
      (fun _ _ => none) (fun _ _ => .confirm 0 (fun _ => .done)) .done)) .done

/-- The same move as `mute (some true)`, but the step `confirm` is made twice. -/
def muteTwice : VPlan 0 0 1 3 0 1 1 1 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .confirm 0 (fun _ => .confirm 0 (fun _ => .done))) .done) .done

/-- After the delivery a step `early`, then a step `confirm` under the same number: the
condition `Settle.Tame` is violated. -/
def untamed : VPlan 0 0 1 3 0 1 1 2 :=
  .start 0 (.cons false .nil)
    (fun _ _ => .land 0 (.cons (.shift 7) .nil) (.cons (.shift 0) .nil) (fun _ _ => none)
      (fun _ _ => .early 0 0 (.confirm 0 (fun _ => .done))) .done) .done

theorem untamed_not_tame : ¬ Tame untamed := fun hh =>
  ((hh.1 (noObs _ 1) (noObs _ 1)).1 false none).1.1 rfl

/-- Boundaries. The parameters and the payoff are those of `known_counts`. The six lines of
the statement come in this order.

* `muteRefused`: Bob rejected the attempt, the rule `fixF` does not apply, the step `confirm`
  brings nothing, and the key is issued in no variant.
* `muteRestart`: a restart of Alice after the delivery clears the wait, and the step `confirm`
  does not give the key.
* `muteLost`: Alice stopped waiting for the attempt while it was still in flight; no key.
* `muteTwice`: the second step `confirm` changes nothing, and the key is issued once in all 32
  variants.
* `untamed`: a step `confirm` after a step `early`. In the game `veilK` the wait is already
  cleared and the key is issued in no variant; in the game `LateAcc.veilA` the translation of
  the same strategy gives the key in all 32. Without the condition `Settle.Tame` the equality
  `known_game` does not hold. Two lines. -/
theorem known_edges :
    veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteRefused [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteRestart [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteLost [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] muteTwice [(some 0, some 0)] (fun _ => none) [] [] [] = 32 ∧
      veilK (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] untamed [(some 0, some 0)] (fun _ => none) [] [] [] = 0 ∧
      veilA (fun (_ : Unit) (_ : BitVec (((0 + 0) + 3) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (streamText []) heldLeaf noCont noCont () (init 1) [] [] []
        Watch.start State.start [] (echoFix noTab untamed) [(some 0, some 0)] (fun _ => none)
        [] [] [] = 32 := by
  decide

end Small

/-! ## Bounds for the game `veilK` -/

section Top

variable {s w m : Nat}

/-- Transfer of the two-world comparison to the game `veilK`: every bound of the form
`Rollover.SecTilt` for the pair of games `LateAcc.accGame` of the strategy `echoFix noTab P`
holds for the pair of games `veilK` of the strategy `P`, with the same number. The conditions
are those of `known_game`: `Settle.Tame` on the strategy; `BlindT`, `BlindL`, `BlindC` and
`Routes.Flat` on the block-choice rules and the payoffs of both worlds. -/
theorem known_tilt
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt0 txt1 : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m →
      Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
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
        accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p (echoFix noTab P) pool)
      (fun kd k pool =>
        accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p (echoFix noTab P) pool)
      R β) :
    SecTilt s w p
      (fun kd k pool => knownGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => knownGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p P pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) k p (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_game hash (dh kd) txt0 (L0 kd) (C0 kd) (D0 kd) (fc0 kd) (fd0 kd) t0 (l0 kd) (c0 kd)
        (d0 kd) k p P tm pool
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p P pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) k p (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_game hash (dh kd) txt1 (L1 kd) (C1 kd) (D1 kd) (fc1 kd) (fd1 kd) t1 (l1 kd) (c1 kd)
        (d1 kd) k p P tm pool
  rw [e0, e1]
  exact ht

/-- Transfer of an upper bound to the game `veilK`: every bound of the form
`ChainBad.SecBound` for the game `LateAcc.accGame` of the strategy `echoFix noTab P` holds for
the game `veilK` of the strategy `P`, with the same number. The conditions are those of
`known_game`: `Settle.Tame` on the strategy; `BlindT`, `BlindL`, `BlindC` and `Routes.Flat` on
the block-choice rule and the payoffs. -/
theorem known_bound
    (hash : List Bool → BitVec (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) → BitVec (w+1))
    (dh : List Bool → BitVec (8 * (s+1)) → BitVec (w+1))
    (txt : Nat → Sys → State (8 * (s+1)) (w+1) (w+1) (w+1) m → Option (BitVec (8 * (s+1))))
    (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (tm : Tame P)
    (L : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (C D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) (R β : Nat)
    (bt : BlindT txt) (bl : ∀ kd, BlindL (L kd)) (bc : ∀ kd, BlindC (C kd))
    (bd : ∀ kd, BlindC (D kd)) (fc : ∀ kd, Flat (C kd)) (fd : ∀ kd, Flat (D kd))
    (hb : SecBound s w p
      (fun kd k pool =>
        accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p (echoFix noTab P) pool) R β) :
    SecBound s w p
      (fun kd k pool => knownGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) R β := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
        knownGame hash (dh kd) txt (L kd) (C kd) (D kd) k p P pool) =
      (fun kd k pool =>
        accGame hash (dh kd) txt (L kd) (C kd) (D kd) k p (echoFix noTab P) pool) :=
    funext fun kd => funext fun k => funext fun pool =>
      known_game hash (dh kd) txt (L kd) (C kd) (D kd) (fc kd) (fd kd) bt (bl kd) (bc kd)
        (bd kd) k p P tm pool
  rw [e0]
  exact hb

/-- The last session in the game `veilK`, two-world comparison: `19r + 3q + 4 · (p + 3r)`, the
number of `LateAcc.acc_carry_sec`. The adversary brings the sender late answers; he need not
name its string at delivery where he knows it. Conditions. In each sending the strategy reads
at most `m` routes of `m + 1` (`VPlan.Incomplete`) and does not place a step `confirm i` after
a step `early i` (`Settle.Tame`). Two streams of the same shape (`SameShape`). The payoffs
`C0`, `C1`, `D0`, `D1` are bounded by the number `M` (`Bounded`), and do not read Alice's wait
marks (`Settle.BlindC`), the rest of the strategy or the attempts in flight
(`Routes.Flat`). -/
theorem known_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 D0 D1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (d0 : ∀ kd, Bounded M (D0 kd)) (d1 : ∀ kd, Bounded M (D1 kd))
    (c0 : ∀ kd, BlindC (C0 kd)) (c1 : ∀ kd, BlindC (C1 kd))
    (f0 : ∀ kd, BlindC (D0 kd)) (f1 : ∀ kd, BlindC (D1 kd))
    (fc0 : ∀ kd, Flat (C0 kd)) (fc1 : ∀ kd, Flat (C1 kd))
    (fd0 : ∀ kd, Flat (D0 kd)) (fd1 : ∀ kd, Flat (D1 kd)) :
    SecTilt s w p
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) (D0 kd) k p P pool)
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) (D1 kd) k p P pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q + 4 * (p + 3 * r)) :=
  known_tilt (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd)
    (streamText codes0) (streamText codes1) p P tm
    (fun _ => leafX M (onHist (seenV T))) (fun _ => leafX M (onHist (seenV T))) C0 C1 D0 D1 _ _
    (blind_stream codes0) (blind_stream codes1)
    (fun _ => blind_leafX M (seenV T)) (fun _ => blind_leafX M (seenV T)) c0 c1 f0 f1
    fc0 fc1 fd0 fd1
    (acc_carry_sec codes0 codes1 same p (echoFix noTab P)
      (echoFix_incomplete _ _ inc) T M C0 C1 D0 D1 b0 b1 d0 d1)

/-- The last session in the game `veilK`, bad outcome: `11r + 2q + 2 · (p + 3r)`, the number
of `LateAcc.acc_last_bad`. Conditions. In each sending the strategy reads at most `m` routes
of `m + 1` (`VPlan.Incomplete`) and does not place a step `confirm i` after a step `early i`
(`Settle.Tame`). The payoff `D` after a matched late answer is at most one (`Bounded 1`), and
does not read Alice's wait marks (`Settle.BlindC`), the rest of the strategy or the attempts in
flight (`Routes.Flat`). -/
theorem known_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) (tm : Tame P)
    (D : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (hD : ∀ kd, Bounded 1 (D kd)) (bd : ∀ kd, BlindC (D kd)) (fd : ∀ kd, Flat (D kd)) :
    SecBound s w p
      (fun kd k pool => knownGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (D kd) k p P
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q + 2 * (p + 3 * r)) :=
  known_bound (Toeplitz.hash (w+1)) (fun kd => Toeplitz.hash (w+1) kd) (streamText codes) p P
    tm (fun _ => leafX 1 (onHist badSplit)) (fun _ => stopX 1 (onHist badSplit)) D _ _
    (blind_stream codes) (fun _ => blind_leafX 1 badSplit) (fun _ => blind_stopX 1 badSplit) bd
    (fun _ => flat_stopX 1 _) fd
    (acc_last_bad codes p (echoFix noTab P) (echoFix_incomplete _ _ inc) D
      hD)

end Top

end Known
end Retry
