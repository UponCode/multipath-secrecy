import Chain

set_option autoImplicit false

/-!
# The rule and the layout of the bench in the two-session theorem (stage M41)

`Chain.lean` proves the two-session theorem for any rule that chooses keys by the log of the
first session and for a cutting of the secret whose uniformity is given as a premise
(`Chain.Uniform`). The bench chooses keys by its own rule (the data keys held by Alice with the
smallest names) and cuts the secret from bytes by its own layout. Here both places are
translated into the game.

## Names of rounds

In the game the piece number is the ordinal number of the delivery of an attempt to the
receiver, and the mask of an attempt is named by its place in the pool: the initial masks stand
at the places `0, …, p - 1`, and every delivery of an attempt appends two new ones to the pool
(`Retry.grown`). The bench names a mask by a number: the initial ones are `8, …, 15`, the two
masks after an attempt under the mask `n` are `2n` and `2n + 1` (section 2 of `pilot/SPEC.md`);
it names a data key by the name of the mask of its attempt. The log of the game has neither a
place nor a name. The bridge has two steps.

First step: the places of masks and the key supply are written into the strategy
(`annotate N tk P`). After every delivery of an attempt under the mask at the place `i`, the
strategy makes the step `deliver N (i, 0)`: it brings the receiver a packet under the piece
number `N` whose first part records `i`. It makes the same step after an answer under the mask
`i` on which Alice's ledger issued a key (`Resume.gives`): the device considers a key its own
not when the confirmation arrived but when it processed it, and after a restart before the
answer it never considers it so. The third kind of step is needed by `Ticket.lean`: before a
sending under the piece `n` of the block number `j` for which `tk j`, the strategy makes the
step `deliver (N + 1) (n, 0)`, a mark "a control block is sealed under this piece"; if `tk` is
false everywhere, there are no such steps. If there are no more than `N` pieces, the piece
number `N` or `N + 1` does not exist, and the step changes only the log (`check_beyond`): the
pieces, the forgery mark and the history of the receiver are as before. On the bench it is
answered by a frame under a name whose key the receiver does not have; the device does not
accept such a frame (section 6 of `pilot/SPEC.md`). The indices of the strategy `e`, `r`, `q`
do not change, nor does the number of channels read (`annotate_incomplete`), and no block
requests are added (`annotate_skipsFrom`). One record per delivery is added to the log: an open
record of a packet whose content the strategy knows itself.

Second step: the names of the bench are computed from the places (`growNames`, `benchNames`).
The initial `p` masks are named `p, …, 2p - 1` (on the bench `p = 8`), the two masks appended by
the delivery of an attempt under the mask with the name `n` are `2n` and `2n + 1`; a piece is
named by the name of the mask of its attempt. The order by place and the order by name diverge
when the attempts are delivered not in the order of the names of their masks (an example in
`transfer_counts`), so the rule sorts by name.

About the number of pieces the following is proved. One step with a name, with at most `N`
pieces, changes only the log (`check_beyond`). The leaves of the game with more than `R` pieces
contribute nothing to the count if the game is started with `pieces + r ≤ R` (`cells_bound`):
every delivery appends a piece and decreases the index. There is no separate theorem that every
step with a name in the game is executed with at most `N` pieces; the two-session theorems
below are stated with the condition `r ≤ R`, under which this holds step by step (`fits_send`,
`fits_check`, `fits_grow`, `fits_down`).

## The rule of the bench

`slotList` reads from the log the places of the masks of the attempts, `confList` the places on
which a key was issued, `benchNames` translates places into names of the bench. `benchList`
orders by name the pieces whose keys Alice's device holds unused (the key is issued, Alice sent
nothing under the piece), `selBench p N t` takes the first `t` of them, if there is one more,
for the ticket, and both its copies are in place. This rule is a function of the log of the
first session without observations of the rounds, so `Chain.toeplitz_two` applies to it. The
rule gives either nothing or a valid list for the candidates `0, …, R - 1` (`selBench_ok`), and
Alice's copy of every piece taken is in place (`selBench_held`). That the rule read this way is
the rule of the device itself by its ledger and names is proved in `Rule.lean`.

## The byte layout

The bench reads the pad parts of the data keys as bytes in order, in a byte the high bit first
(`bitsBE`, `Toeplitz.blist`). The hash key of the data tag is the first 1032 bytes, of which
8255 bits are read: the last bit is not read. The hash key of the round is the next 1064 bytes,
8511 bits, and again the last bit is not read. Then eight masks of 8 bytes each, the high bit
first. `cutDB`, `cutKB`, `cutPB` record this in bits, and this cutting is uniform
(`cut_uniform_bench`): each secret is obtained from the same number `2^7298` of sets of three
keys.

## What is proved

* `annotate`, `annotate_incomplete`, `annotate_skipsFrom`, `check_beyond`: written-in places of
  masks: a strategy of the same shape; one step with a name, with at most `N` pieces, changes
  only the log.
* `veilG_sub_invR`, `veilG_invR`, `Fits`, `cells_bound`: a property that depends on the index
  of the strategy; the leaves with more than `R` pieces contribute nothing if
  `pieces + r ≤ R` at the start.
* `slotList`, `confList`, `growNames`, `cellNames`, `benchNames`, `benchOrder`, `heldAt`,
  `benchList`, `selBench`, `selBench_ok`, `selBench_held`: the rule of the bench as a rule of
  choice by the log.
* `pilot3_two_bench`: the two-session theorem with the rule of the bench and the cutting of the
  model.
* `words_cons`, `words_blist`, `maskBE`, `lists_maskBE`, `poolBE`, `lists_poolBE`, `bitsBE`,
  `keys_bitsBE`, `lists_skip`, `cutDB`, `cutKB`, `cutPB`, `cut_uniform_bench`,
  `pilot3_bench_fit`, `pilot3_bench_bytes`: the layout of the bench and its uniformity.
* `pilot3_device`: the two-session theorem with the rule and the layout of the bench: the
  fraction of "yes" in one world is not greater than the fraction in the other plus
  `(48r + 8q + 19r₂ + 3q₂) / 2^64`.
* `transfer_counts`: the definitions are not empty.

## What is not here

* The rule of the device by its ledger and names. That the rule read from the log names the
  same pieces as the rule of the device (the keys issued by the ledger, by the names of
  `Devices.lean`), and that the condition on the ledger in `Chain.takeKeys` does not fire on
  them, is proved in `Rule.lean` (`Rule.rule_eq`, `Rule.device_names`, `Rule.pilot3_ledger`).
* Equality of the count of the game `annotate N tk P` with the count of the game `P`.
* Statements about the program of the bench: that it executes the rules of `Devices.lean` and
  this selection rule is checked by tests and vectors, not by a theorem.
* The reading of bytes by the bench. That `pilot/oem_pilot.py` reads the keys and the masks as
  recorded in `cutDB`, `cutKB`, `cutPB` is checked by the vectors `pilot/vectors-rollover.json`
  computed by this module; there is no proof about the Python code.
* The ticket, the receipt and two closings at different moments: they are introduced into the
  game and into the bound in `Ticket.lean` and `Rollover.lean`. Intermediate files and a
  repeat of a command after a failure are not steps of the game.
* Bob as the issuing side; three or more sessions (`Rollover.sessions_tilt`). Keys loaded
  without rounds are not made by the bench since V5.13.
* Everything that is named as absent in `Chain.lean`.

The bounds refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Transfer

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize cellsSum_congr
  cellsSum_mass cellsSum_len modifyAt_length)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev look step init memoFind gives holdsA aliceSends)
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

/-! ## Names of rounds in the log -/

section Annotate

variable {d v w c m : Nat}

/-- The place of the mask of an attempt in the pool as the first part of a packet. -/
def slotWord (i : Nat) : BitVec d := BitVec.ofNat d i

/-- The strategy `P` in which, after every delivery of an attempt under the mask at the place
`i` of the pool (the branch where the attempt is delivered and a piece appeared), stands the
step `deliver N (i, 0)`: a packet under the piece number `N` whose first part records the place
`i`. The same step stands after an answer under the mask `i` on which Alice's ledger issued a
key (the branch `true` of the step `confirm`). Before a sending under the piece `n` of the block
number `j` for which `tk j`, stands the step `deliver (N + 1) (n, 0)`: a mark of a control block
for `Ticket.lean`. If there are no pieces with the numbers `N` and `N + 1`, such a step changes
nothing but the log (`check_beyond`); on the bench it is answered by a frame under a name
without a key, which the device does not accept. The indices of the strategy do not change. The
name of the bench for a place is computed by `benchNames`. -/
def annotate (N : Nat) (tk : Nat → Bool) :
    {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next =>
    match tk j with
    | true =>
      .deliver (N+1) (slotWord n, 0) (fun _ => .send n j (fun p => annotate N tk (next p)))
    | false => .send n j (fun p => annotate N tk (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => annotate N tk (next ok))
  | _, _, _, .start i taps next refused =>
    .start i taps (fun ko to => annotate N tk (next ko to)) (annotate N tk refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo
      (fun acc rp => .deliver N (slotWord i, 0) (fun _ => annotate N tk (next acc rp)))
      (annotate N tk absent)
  | _, _, _, .early i z next => .early i z (annotate N tk next)
  | _, _, _, .confirm i next =>
    .confirm i (fun b =>
      match b with
      | true => .deliver N (slotWord i, 0) (fun _ => annotate N tk (next true))
      | false => annotate N tk (next false))
  | _, _, _, .restartA next => .restartA (annotate N tk next)
  | _, _, _, .restartB next => .restartB (annotate N tk next)
  | _, _, _, .solo i key tg next => .solo i key tg (annotate N tk next)

/-- Writing the names does not change how many channels the strategy reads in each sending. -/
theorem annotate_incomplete (N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), P.Incomplete → (annotate N tk P).Incomplete
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ j next, h => by
    rw [annotate]
    split
    · exact fun _ p => annotate_incomplete N tk (next p) (h p)
    · exact fun p => annotate_incomplete N tk (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => annotate_incomplete N tk (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨h.1, fun ko to => annotate_incomplete N tk (next ko to) (h.2.1 ko to),
      annotate_incomplete N tk refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp _ => annotate_incomplete N tk (next acc rp) (h.1 acc rp),
      annotate_incomplete N tk absent h.2⟩
  | _, _, _, .early _ _ next, h => annotate_incomplete N tk next h
  | _, _, _, .confirm _ next, h => fun b =>
    match b with
    | true => fun _ => annotate_incomplete N tk (next true) (h true)
    | false => annotate_incomplete N tk (next false) (h false)
  | _, _, _, .restartA next, h => annotate_incomplete N tk next h
  | _, _, _, .restartB next, h => annotate_incomplete N tk next h
  | _, _, _, .solo _ _ _ next, h => annotate_incomplete N tk next h

/-- Writing the names adds no requests for blocks. -/
theorem annotate_skips (N : Nat) (tk : Nat → Bool) (j : Nat) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q), Skips j P → Skips j (annotate N tk P)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ j' next, h => by
    rw [annotate]
    split
    · exact fun _ => ⟨h.1, fun p => annotate_skips N tk j (next p) (h.2 p)⟩
    · exact ⟨h.1, fun p => annotate_skips N tk j (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => annotate_skips N tk j (next ok) (h ok)
  | _, _, _, .start _ _ next refused, h =>
    ⟨fun ko to => annotate_skips N tk j (next ko to) (h.1 ko to), annotate_skips N tk j refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp _ => annotate_skips N tk j (next acc rp) (h.1 acc rp),
      annotate_skips N tk j absent h.2⟩
  | _, _, _, .early _ _ next, h => annotate_skips N tk j next h
  | _, _, _, .confirm _ next, h => fun b =>
    match b with
    | true => fun _ => annotate_skips N tk j (next true) (h true)
    | false => annotate_skips N tk j (next false) (h false)
  | _, _, _, .restartA next, h => annotate_skips N tk j next h
  | _, _, _, .restartB next, h => annotate_skips N tk j next h
  | _, _, _, .solo _ _ _ next, h => annotate_skips N tk j next h

theorem annotate_skipsFrom (N : Nat) (tk : Nat → Bool) (j : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (h : SkipsFrom j P) : SkipsFrom j (annotate N tk P) :=
  fun i hi => annotate_skips N tk i P (h i hi)

theorem modifyAt_ge {α β : Type} (f : α → β × α) (dflt : β) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → modifyAt f dflt n l = (dflt, l)
  | 0, [], _ => rfl
  | _+1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, a :: l, h => by
    show ((modifyAt f dflt n l).1, a :: (modifyAt f dflt n l).2) = (dflt, a :: l)
    rw [modifyAt_ge f dflt n l (Nat.le_of_succ_le_succ h)]

theorem getAt_ge {α : Type} : ∀ (n : Nat) (l : List α), l.length ≤ n → getAt n l = none
  | 0, [], _ => rfl
  | _+1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, _ :: l, h => getAt_ge n l (Nat.le_of_succ_le_succ h)

/-- A delivery step under a number that is not among the pieces changes only the log: the
pieces, the forgery mark and the history of the receiver are as before, the answer is a
rejection. -/
theorem check_beyond (h : BitVec d → BitVec v) (N : Nat) (p : Packet d v)
    (st : State d v w c m) (hN : st.cells.length ≤ N) :
    (stepCheck h N p st).1 = false ∧
      (stepCheck h N p st).2 = ⟨st.cells, st.bad, .inr (.checked N p false) :: st.log⟩ ∧
      opened h N p st = none := by
  have e := modifyAt_ge (checkCell h p) (false, false) N st.cells hN
  refine ⟨?_, ?_, ?_⟩
  · show (modifyAt (checkCell h p) (false, false) N st.cells).1.1 = false
    rw [e]
  · show (⟨(modifyAt (checkCell h p) (false, false) N st.cells).2,
        st.bad || (modifyAt (checkCell h p) (false, false) N st.cells).1.2,
        .inr (.checked N p (modifyAt (checkCell h p) (false, false) N st.cells).1.1) :: st.log⟩ :
        State d v w c m) = _
    rw [e, Bool.or_false]
  · show (getAt N st.cells).bind _ = none
    rw [getAt_ge N st.cells hN]
    rfl

end Annotate

/-! ## A property with the index of the strategy -/

section IndexedInvariant

variable {K : Type} {d v w c m : Nat}

/-- `Chain.veilG_sub_inv` for a property that depends both on the state and on the index `r` of
the strategy at this point. The delivery of an attempt decreases the index by one and appends a
piece; an adversary's own sending decreases the index; the other steps do not change it. -/
theorem veilG_sub_invR (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (I : Nat → State d v w c m → Prop)
    (hS : ∀ r n x st, I r st → I r (stepSend h n x st).2)
    (hK : ∀ r n p st, I r st → I r (stepCheck h n p st).2)
    (hG : ∀ r st ack acc ca cb rp, I (r+1) st → I r (vGrow st ack acc ca cb rp))
    (hD : ∀ r st, I (r+1) st → I r st)
    (La Lb Lc : LeafPay d v w c m) (Ca Cb Cc : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, I r st →
      La e s air lost g st hist ≤ Lb e s air lost g st hist + Lc e s air lost g st hist)
    (hC : ∀ (e r q : Nat) (stop : StopAt d v w c) k s mm air lost g st hist
        (next : VPlan d v w c m e r q) pool fl,
      Ca e stop k s mm air lost g st hist next pool fl ≤
        Cb e stop k s mm air lost g st hist next pool fl +
          Cc e stop k s mm air lost g st hist next pool fl)
    (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m), I r st →
      veilG hash h codes La Ca k s mm air lost g st hist P pool fl ≤
        veilG hash h codes Lb Cb k s mm air lost g st hist P pool fl +
          veilG hash h codes Lc Cc k s mm air lost g st hist P pool fl
  | _, r, _, .done, s, _, air, lost, g, st, hist, _, _, hI => hL r _ s air lost g st hist hI
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    refine feed_le_add _ _ _ _ _ _ _ (fun x => ?_)
      (veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k (next (0, 0)) s mm
        air lost g st hist pool fl hI)
    split
    · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k (next (0, 0))
        s mm air lost g st hist pool fl hI
    · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k _ s mm air lost
        g _ hist pool fl (hS _ n x st hI)
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k _ s mm air lost g
      _ _ pool fl (hK _ n p st hI)
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun a => ?_) (Nat.zero_le _)
      refine mass_le_add _ _ _ _ (fun P => ?_)
      refine mass_le_add _ _ _ _ (fun sm => ?_)
      exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k _ s mm (i :: air)
        lost g st hist _ _ hI
    · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k refused s mm
        air lost g st hist pool fl hI
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_) (Nat.zero_le _)
      exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k _ _ _ _ _ _ _
        hist _ _ (hG _ st _ _ _ _ _ hI)
    · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k absent s mm air
        lost g st hist pool fl hI
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    split
    · refine feed_le_add _ _ _ _ _ _ _ (fun f => ?_)
        (veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl hI)
      split
      · exact hC _ _ _ (.early i z) k s mm air lost g st hist next pool fl
      · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next s mm air
          (i :: lost) g st hist pool fl hI
    · exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next s mm air
        lost g st hist pool fl hI
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact feed_le_add _ _ _ _ _ _ _
      (fun ok => veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k _ _ mm air
        lost _ st hist pool fl hI)
      (veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k (next false) s mm air
        lost g st hist pool fl hI)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next _ mm air air
      g st hist pool fl hI
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next _ mm air lost
      g st hist pool fl hI
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl, hI => by
    simp only [veilG]
    exact trySolo_le_add _ _ _ _ _ _ _ _ _ _ _
      (hC _ _ _ (.solo i key tg) k s mm air lost g st hist next pool fl)
      (fun rest => veilG_sub_invR hash h codes I hS hK hG hD La Lb Lc Ca Cb Cc hL hC k next _ mm
        air lost g st hist rest fl (hD _ st hI))

/-- Leaf payoffs that are equal in all leaves with the property `I r` give equal counts. -/
theorem veilG_invR (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (I : Nat → State d v w c m → Prop)
    (hS : ∀ r n x st, I r st → I r (stepSend h n x st).2)
    (hK : ∀ r n p st, I r st → I r (stepCheck h n p st).2)
    (hG : ∀ r st ack acc ca cb rp, I (r+1) st → I r (vGrow st ack acc ca cb rp))
    (hD : ∀ r st, I (r+1) st → I r st)
    (La Lb : LeafPay d v w c m) (Cf : Cont K d v w c m)
    (hL : ∀ r e s air lost g st hist, I r st →
      La e s air lost g st hist = Lb e s air lost g st hist)
    (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo)
    (air lost : List Nat) (g : Watch) (st : State d v w c m) (hist : List (BitVec d))
    (pool : List (MCell w)) (fl : VFlights (((d + v) + c) + (w + w)) w m) (hI : I r st) :
    veilG hash h codes La Cf k s mm air lost g st hist P pool fl =
      veilG hash h codes Lb Cf k s mm air lost g st hist P pool fl := by
  have ab := veilG_sub_invR hash h codes I hS hK hG hD La Lb noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P s mm air lost g st hist pool fl hI
  have ba := veilG_sub_invR hash h codes I hS hK hG hD Lb La noLeaf Cf Cf noCont
    (fun r e s air lost g st hist hi => Nat.le_of_eq (hL r e s air lost g st hist hi).symm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _) k P s mm air lost g st hist pool fl hI
  rw [veilG_none, Nat.add_zero] at ab ba
  exact Nat.le_antisymm ab ba

/-- The number of pieces plus the remaining index `r` is not greater than `R`. -/
def Fits (R r : Nat) (st : State d v w c m) : Prop := st.cells.length + r ≤ R

theorem fits_send (h : BitVec d → BitVec v) (R : Nat) :
    ∀ r n x (st : State d v w c m), Fits R r st → Fits R r (stepSend h n x st).2 :=
  fun r n x st hI => by
    show (modifyAt (sendCell h x) (0, 0) n st.cells).2.length + r ≤ R
    rw [modifyAt_length]
    exact hI

theorem fits_check (h : BitVec d → BitVec v) (R : Nat) :
    ∀ r n p (st : State d v w c m), Fits R r st → Fits R r (stepCheck h n p st).2 :=
  fun r n p st hI => by
    show (modifyAt (checkCell h p) (false, false) n st.cells).2.length + r ≤ R
    rw [modifyAt_length]
    exact hI

theorem fits_grow (R : Nat) :
    ∀ r (st : State d v w c m) ack acc ca cb rp, Fits R (r+1) st →
      Fits R r (vGrow st ack acc ca cb rp) :=
  fun r st ack acc ca cb rp hI => by
    show (st.cells ++ [newChunk true ack acc ca cb]).length + r ≤ R
    have hI' : st.cells.length + (r + 1) ≤ R := hI
    rw [List.length_append]
    simp only [List.length_singleton]
    omega

theorem fits_down (R : Nat) : ∀ r (st : State d v w c m), Fits R (r+1) st → Fits R r st :=
  fun r st hI => by
    have hI' : st.cells.length + (r + 1) ≤ R := hI
    show st.cells.length + r ≤ R
    omega

/-- A leaf payoff zeroed in the leaves where there are more than `R` pieces. -/
def fitLeaf (R : Nat) (L : LeafPay d v w c m) : LeafPay d v w c m :=
  fun e s air lost g st hist => if st.cells.length ≤ R then L e s air lost g st hist else 0

/-- There are never more pieces than the initial index `r` of the strategy: every delivery of
an attempt appends one piece and decreases the index by one. In the form of a count: the leaves
with more than `R` pieces contribute nothing if the game is started with `Fits R r`. -/
theorem cells_bound (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (R : Nat) (L : LeafPay d v w c m)
    (Cf : Cont K d v w c m) (k : K) {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys)
    (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) (hI : Fits R r st) :
    veilG hash h codes L Cf k s mm air lost g st hist P pool fl =
      veilG hash h codes (fitLeaf R L) Cf k s mm air lost g st hist P pool fl :=
  veilG_invR hash h codes (Fits R) (fits_send h R) (fits_check h R) (fits_grow R)
    (fits_down R) L (fitLeaf R L) Cf
    (fun r e s air lost g st hist hi => by
      have hi' : st.cells.length + r ≤ R := hi
      show L e s air lost g st hist =
        if st.cells.length ≤ R then L e s air lost g st hist else 0
      rw [ite_eq_left (by omega)])
    k P s mm air lost g st hist pool fl hI

end IndexedInvariant

/-! ## The rule of the bench as a selection rule -/

section Rule

variable {d v w c m : Nat}

/-- The places of the masks of the attempts by the log, from the old piece to the new one. A
record of the delivery of an attempt (`.inl`) followed by a record of a packet under some number
gives the number from the first part of this packet. A record of a delivery without such a
record gives `0`. The function does not read the observations of the rounds. In the log of the
game of the strategy `annotate N tk P` every record of a delivery is followed by a record of the
place of its mask. -/
def slotList : List (Event d v w c m) → List Nat
  | .inr (.checked _ p _) :: .inl _ :: log => slotList log ++ [p.1.toNat]
  | .inl _ :: log => slotList log ++ [0]
  | _ :: log => slotList log
  | [] => []

/-- The places of the masks of the attempts on which Alice issued a key, by the log. A record
of a packet under the number `N` that does not stand immediately after a record of the delivery
of an attempt gives the number from the first part of the packet. A record immediately after a
delivery, the place of the mask of this delivery (`slotList`), is not included here. In the log
of the game of the strategy `annotate N tk P` such a record appears after an answer on which
Alice's ledger issued a key (`Resume.gives`). -/
def confList (N : Nat) : List (Event d v w c m) → List Nat
  | .inr (.checked _ _ _) :: .inl _ :: log => confList N log
  | .inr (.checked n p _) :: log =>
    if n = N then p.1.toNat :: confList N log else confList N log
  | _ :: log => confList N log
  | [] => []

/-- The names of the masks of the pool after the deliveries of attempts under the masks at the
places `slots` (from old to new), if before them the names of the places are `names`. The
delivery of an attempt appends two masks to the pool (`Retry.grown`); the bench names them `2n`
and `2n + 1`, where `n` is the name of the mask of the attempt (section 2 of `pilot/SPEC.md`).
A place outside the pool is taken to have the name `0`. -/
def growNames (names : List Nat) : List Nat → List Nat
  | [] => names
  | i :: slots => growNames (names ++ [2 * names.getD i 0, 2 * names.getD i 0 + 1]) slots

/-- The names of the pieces, if the names of the places of masks before the deliveries are
`names`: a piece is named by the name of the mask of its attempt as it was at the moment of
delivery. -/
def cellNames (names : List Nat) : List Nat → List Nat
  | [] => []
  | i :: slots =>
    names.getD i 0 :: cellNames (names ++ [2 * names.getD i 0, 2 * names.getD i 0 + 1]) slots

/-- The names of the initial `p` masks of the pool: `p, …, 2p - 1` (on the bench `p = 8`: the
names 8…15). -/
def rootNames (p : Nat) : List Nat := (List.range p).map (fun k => p + k)

/-- The names of the pieces on the bench by the places of the masks of their attempts, from the
old piece to the new one. -/
def benchNames (p : Nat) (slots : List Nat) : List Nat := cellNames (rootNames p) slots

/-- Insertion of the number `a` into a list in ascending order of the key `key`. -/
def insertBy (key : Nat → Nat) (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if key a ≤ key b then a :: b :: l else b :: insertBy key a l

/-- Insertion sort in ascending order of the key; with equal keys the order is kept. -/
def sortBy (key : Nat → Nat) : List Nat → List Nat
  | [] => []
  | a :: l => insertBy key a (sortBy key l)

theorem insertBy_perm (key : Nat → Nat) (a : Nat) :
    ∀ l : List Nat, (insertBy key a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    show (if key a ≤ key b then a :: b :: l else b :: insertBy key a l).Perm (a :: b :: l)
    split
    · exact List.Perm.refl _
    · exact ((insertBy_perm key a l).cons b).trans (List.Perm.swap a b l)

theorem sortBy_perm (key : Nat → Nat) : ∀ l : List Nat, (sortBy key l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (insertBy_perm key a (sortBy key l)).trans ((sortBy_perm key l).cons a)

/-- The piece numbers from `0, …, len - 1` with the property `ok`, in ascending name. -/
def benchOrder (names : List Nat) (ok : Nat → Bool) (len : Nat) : List Nat :=
  sortBy (fun k => names.getD k 0) ((List.range len).filter ok)

/-- The key of the piece `k` is present at Alice's device and unused, by the log: Alice's copy
is in place (the confirmation arrived, Alice sent nothing under the piece) and on the answer
under the mask of its attempt the ledger issued a key (`confList`). For the rollover the device
takes only such keys: a piece whose attempt's answer it has not yet processed or lost at a
restart it does not consider a key. -/
def heldAt (slots conf : List Nat) (fl : List (Bool × Bool)) (k : Nat) : Bool :=
  (fl.getD k (false, false)).1 && conf.contains (slots.getD k 0)

/-- The pieces whose keys Alice's device holds unused, in ascending name of the bench; all of
it is read from the log. -/
def benchList (p N : Nat) (log : List (Event d v w c m)) : List Nat :=
  benchOrder (benchNames p (slotList log))
    (heldAt (slotList log) (confList N log) (flags log)) (flags log).length

/-- The rule of the bench as a selection rule by the log with `p` initial masks and the
reserved index `N`: take `t` pieces with the smallest names of the bench among those whose keys
Alice's device holds unused (`benchList`), in the order of the names, if there is one more such
piece for the ticket and both its copies are in place; otherwise nothing. -/
def selBench (p N t : Nat) (log : List (Event d v w c m)) : List Nat :=
  if t < (benchList p N log).length ∧
      both ((benchList p N log).getD t 0) (flags log) = true then
    (benchList p N log).take t
  else []

theorem benchOrder_nodup (names : List Nat) (ok : Nat → Bool) (len : Nat) :
    (benchOrder names ok len).Nodup :=
  (sortBy_perm _ _).nodup_iff.mpr ((List.nodup_range).filter _)

theorem benchOrder_mem (names : List Nat) (ok : Nat → Bool) (len : Nat) (k : Nat)
    (hk : k ∈ benchOrder names ok len) : k < len ∧ ok k = true := by
  have hm := (sortBy_perm _ _).mem_iff.mp hk
  rcases List.mem_filter.mp hm with ⟨hr, hf⟩
  exact ⟨List.mem_range.mp hr, hf⟩

/-- The rule of the bench gives either nothing or a valid list (`Chain.OkSel`) for the
candidates `0, …, R - 1`, if there are at most `R` pieces. -/
theorem selBench_ok (p N t R : Nat) (log : List (Event d v w c m))
    (hR : (flags log).length ≤ R) :
    selBench p N t log = [] ∨ OkSel (List.range R) t (selBench p N t log) := by
  unfold selBench
  split
  · rename_i hc
    right
    refine ⟨(benchOrder_nodup _ _ _).sublist (List.take_sublist _ _), ?_, fun n hn => ?_⟩
    · rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt hc.1)
    · exact List.mem_range.mpr (Nat.lt_of_lt_of_le
        (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).1 hR)
  · left
    rfl

theorem look_map_snd (n : Nat) (st : State d v w c m) :
    (look (false, false) n (st.cells.map present)).1 = (heldKey n st).isSome := by
  have e : look (false, false) n (st.cells.map present) =
      present (look (⟨none, none, none⟩ : Cell d v) n st.cells) :=
    look_image present (⟨none, none, none⟩ : Cell d v) n st.cells
  rw [e]
  rfl

theorem getD_look {α : Type} (dflt : α) : ∀ (k : Nat) (l : List α), l.getD k dflt = look dflt k l
  | 0, [] => rfl
  | _+1, [] => rfl
  | 0, _ :: _ => rfl
  | k+1, _ :: l => getD_look dflt k l

/-- Under the rule of the bench only pieces whose copy of Alice's is in place are taken: in a
leaf of the game where the log correctly describes the copies (`Chain.Inv`), every number of
the list is a piece held by Alice. -/
theorem selBench_held (p N t : Nat) (st : State d v w c m) (hI : Inv st) (n : Nat)
    (hn : n ∈ selBench p N t (strip st).log) : (heldKey n st).isSome = true := by
  unfold selBench at hn
  split at hn
  · have hk := (benchOrder_mem _ _ _ n (List.mem_of_mem_take hn)).2
    have hk1 : ((flags (strip st).log).getD n (false, false)).1 = true := by
      unfold heldAt at hk
      exact (Bool.and_eq_true _ _).mp hk |>.1
    have e : flags (strip st).log = st.cells.map present := by
      show flags (st.log.map stripEv) = _
      rw [flags_strip]
      exact hI.symm
    rw [e, getD_look, look_map_snd] at hk1
    exact hk1
  · exact nomatch hn

end Rule

/-! ## The two-session theorem for the rule of the bench -/

section Bench

variable {m m2 : Nat}

/-- The two-session theorem for `IC-PILOT-3` in which the keys of the second session are chosen
by the rule of the bench: the data keys with the smallest names of the bench that Alice holds
(`selBench p t`, where `p` is the number of initial masks of the first session). The strategy
of the first session is any strategy `P0` into which the places of masks are written
(`annotate R tk P0`): after every delivery of an attempt, a packet with the place of its mask
under the piece number `R`. The candidates are the piece numbers `0, …, R - 1`. The statement
and the other conditions are as in `Chain.pilot3_two`: the fraction of "yes" in the first world
is not greater than the fraction in the second plus `(48r + 8q + 19r₂ + 3q₂) / 2^64`.

The condition `r ≤ R` is not used in the proof. It is written so that the statement refers to a
game in which the steps with names are only records in the log: under it the number of pieces
is at most `R` at every step (`Fits`, `cells_bound`), and the step under the piece number `R`
finds no piece (`check_beyond`). Without it a step with a name could consume the copy of the
receiver under the piece `R`.

What this gives for the bench: the selection rule gives either nothing or a valid list of
pieces held by Alice (`selBench_ok`, `selBench_held`). That this rule is the rule of the device
by its ledger and names, and that the condition on the ledger in `Chain.takeKeys` does not fire
on the named pieces, is proved in `Rule.lean`. -/
theorem pilot3_two_bench (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (tk : Nat → Bool) {e r q : Nat} (_fits : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0) (p2 rest : Nat)
    (fit : t * (8 * (1023+1)) =
      tagKeyBits 1023 63 + (roundKeyBits 1023 63 + (p2 * (63+1) + rest)))
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 m → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log 1023 63 m → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (chainLeaf (List.range R) t (selBench p R t) (second (cutD (tagKeyBits 1023 63))
            (cutK (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutP (tagKeyBits 1023 63) (roundKeyBits 1023 63) p2) codesB0 M T D0 p2 P2) Rf))
        (secondSize 1023 63 m2 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (chainLeaf (List.range R) t (selBench p R t) (second (cutD (tagKeyBits 1023 63))
              (cutK (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutP (tagKeyBits 1023 63) (roundKeyBits 1023 63) p2) codesB1 M T D1 p2 P2) Rf))
          (secondSize 1023 63 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) :=
  pilot3_two codes0 codes1 hlen (List.range R) List.nodup_range t (R - t)
    (by rw [List.length_range]; omega) (selBench p R t) p (annotate R tk P0)
    (annotate_incomplete R tk P0 inc) (annotate_skipsFrom R tk codes1.length P0 sk) p2 rest fit
    codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

end Bench

/-! ## The byte layout of the bench -/

section Bytes

open KeyGrowth (joinKey mass_split outOf_joinKey padOf_joinKey)

theorem joinKey_cons {n : Nat} (b : Bool) (x : BitVec n) (p : BitVec 1) :
    joinKey (g := n + 1) (w := 1) (BitVec.cons b x) p =
      BitVec.cons b (joinKey (g := n) (w := 1) x p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [joinKey, BitVec.getLsbD_append, BitVec.getLsbD_cons]
  by_cases h0 : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    simp
  · have hn : i - 1 < n + 1 := by omega
    by_cases hl : i = n + 1
    · subst hl
      simp
    · have hl' : i - 1 ≠ n := by omega
      simp [h0, hl, hl']

/-- Strings of `n + 1` bits are a high bit and `n` low ones: the sum over them decomposes by the
high bit. -/
theorem words_cons : ∀ (n : Nat) (F : BitVec (n+1) → Nat),
    mass (words (n+1)) F =
      mass (words n) (fun x => F (BitVec.cons false x) + F (BitVec.cons true x))
  | 0, F => by
    rw [words_one, words_zero]
    have e0 : BitVec.cons false (0 : BitVec 0) = (0 : BitVec 1) := by decide
    have e1 : BitVec.cons true (0 : BitVec 0) = (1 : BitVec 1) := by decide
    rw [e0, e1]
  | n+1, F => by
    rw [mass_split (g := n + 1) (w := 1),
      words_cons n (fun o => mass (words 1) (fun p => F (joinKey o p))),
      mass_split (g := n) (w := 1)]
    refine mass_congr _ (fun x => ?_)
    simp only [words_one, joinKey_cons]
    omega

theorem blist_cons {n : Nat} (b : Bool) (x : BitVec n) :
    Toeplitz.blist (BitVec.cons b x) = b :: Toeplitz.blist x := by
  show (BitVec.cons b x).msb :: Toeplitz.blist ((BitVec.cons b x).setWidth n) = _
  rw [BitVec.msb_cons, BitVec.setWidth_cons]

/-- The sum over all strings of `n` bits of a function of their bits in the order of the bench
(high first) is the sum over all lists of `n` bits. -/
theorem words_blist : ∀ (n : Nat) (F : List Bool → Nat),
    mass (words n) (fun x => F (Toeplitz.blist x)) = mass (Toeplitz.lists n) F
  | 0, F => by
    rw [words_zero]
    show F [] = F [] + 0
    rfl
  | n+1, F => by
    rw [words_cons n, Toeplitz.lists_split,
      ← words_blist n (fun l => F (false :: l) + F (true :: l))]
    refine mass_congr _ (fun x => ?_)
    rw [blist_cons, blist_cons]

/-- The first `n` bits of a list as a string, the first bit being the high one; and the rest
of the list. If there are not enough bits, the missing ones are taken as zeros. -/
def maskBE : (n : Nat) → List Bool → BitVec n × List Bool
  | 0, l => (0, l)
  | _+1, [] => (0, [])
  | n+1, b :: l => (BitVec.cons b (maskBE n l).1, (maskBE n l).2)

theorem lists_maskBE : ∀ (n k : Nat) (G : BitVec n → List Bool → Nat),
    mass (Toeplitz.lists (n + k)) (fun l => G (maskBE n l).1 (maskBE n l).2) =
      mass (words n) (fun x => mass (Toeplitz.lists k) (fun y => G x y))
  | 0, k, G => by
    rw [Nat.zero_add, words_zero]
    rfl
  | n+1, k, G => by
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e, Toeplitz.lists_split]
    show mass (Toeplitz.lists (n + k)) (fun l =>
      G (BitVec.cons false (maskBE n l).1) (maskBE n l).2 +
        G (BitVec.cons true (maskBE n l).1) (maskBE n l).2) = _
    rw [lists_maskBE n k (fun x y => G (BitVec.cons false x) y + G (BitVec.cons true x) y),
      words_cons n]
    refine mass_congr _ (fun x => ?_)
    exact mass_add _ _ _

/-- A pool of `p` common masks of `w` bits, read in sequence from a list of bits, the first bit
of each mask being the high one (this is how the bench reads masks from bytes). -/
def poolBE (w : Nat) : Nat → List Bool → List (MCell w)
  | 0, _ => []
  | p+1, l => (some (maskBE w l).1, some (maskBE w l).1) :: poolBE w p (maskBE w l).2

theorem lists_poolBE (w rest : Nat) : ∀ (p : Nat) (G : List (MCell w) → Nat),
    mass (Toeplitz.lists (p * w + rest)) (fun l => G (poolBE w p l)) =
      2^rest * cellsSum (mconc w) (start p) G
  | 0, G => by
    rw [Nat.zero_mul, Nat.zero_add]
    show mass (Toeplitz.lists rest) (fun _ => G []) = 2^rest * G []
    rw [mass_const, Toeplitz.lists_length]
  | p+1, G => by
    have e : (p + 1) * w + rest = w + (p * w + rest) := by
      rw [Nat.succ_mul]
      omega
    rw [e]
    show mass (Toeplitz.lists (w + (p * w + rest))) (fun l =>
      (fun (x : BitVec w) (y : List Bool) => G ((some x, some x) :: poolBE w p y))
        (maskBE w l).1 (maskBE w l).2) = _
    rw [lists_maskBE w (p * w + rest) (fun x y => G ((some x, some x) :: poolBE w p y))]
    show _ = 2^rest * mass ((words w).map (fun x => (some x, some x)))
      (fun cell => cellsSum (mconc w) (start p) (fun cells => G (cell :: cells)))
    rw [mass_map, ← mass_scale_left]
    refine mass_congr _ (fun x => ?_)
    exact lists_poolBE w rest p (fun pool => G ((some x, some x) :: pool))

/-- The bits of a set of strings in a row in the order of the bench: the strings in order, in
each the high bit first. This is how the bench reads the pad parts of the data keys: bytes in
order, in a byte the high bit first (`Toeplitz.blist`). -/
def bitsBE {d : Nat} : List (BitVec d) → List Bool
  | [] => []
  | y :: ys => Toeplitz.blist y ++ bitsBE ys

theorem keys_bitsBE {d : Nat} : ∀ (ns : List Nat) (F : List Bool → Nat),
    cellsSum (fun _ : Nat => words d) ns (fun ys => F (bitsBE ys)) =
      mass (Toeplitz.lists (ns.length * d)) F
  | [], F => by
    show F [] = mass (Toeplitz.lists (0 * d)) F
    rw [Nat.zero_mul]
    rfl
  | _ :: ns, F => by
    have e : (ns.length + 1) * d = d + ns.length * d := by rw [Nat.succ_mul, Nat.add_comm]
    show mass (words d) (fun y => cellsSum (fun _ : Nat => words d) ns
      (fun ys => F (Toeplitz.blist y ++ bitsBE ys))) =
      mass (Toeplitz.lists ((ns.length + 1) * d)) F
    rw [e, lists_append,
      ← words_blist d (fun x => mass (Toeplitz.lists (ns.length * d)) (fun l => F (x ++ l)))]
    refine mass_congr _ (fun y => ?_)
    exact keys_bitsBE ns (fun l => F (Toeplitz.blist y ++ l))

/-- One skipped bit: the sum over lists of `1 + k` bits of a function of the tail is twice the
sum over lists of `k` bits. -/
theorem lists_skip (k : Nat) (G : List Bool → Nat) :
    mass (Toeplitz.lists (1 + k)) (fun l => G (l.drop 1)) = 2 * mass (Toeplitz.lists k) G := by
  have e := lists_take 1 k (fun _ y => G y)
  rw [mass_const, Toeplitz.lists_length] at e
  exact e

variable {d w : Nat}

/-- The hash key of the data tag of the bench: the first `a` bits of the keys in bench order. -/
def cutDB (a : Nat) (ys : List (BitVec d)) : List Bool := (bitsBE ys).take a

/-- The hash key of the round of the bench: after the hash key of the data tag one bit is not
read (the last bit of its last byte), then `b` bits. -/
def cutKB (a b : Nat) (ys : List (BitVec d)) : List Bool := (((bitsBE ys).drop a).drop 1).take b

/-- The masks of the bench: after the hash key of the round again one unread bit, then `p` masks
of `w` bits, the high bit of each first. -/
def cutPB (a b p : Nat) (ys : List (BitVec d)) : List (MCell w) :=
  poolBE w p ((((bitsBE ys).drop a).drop 1).drop b |>.drop 1)

/-- The cutting of the bench is uniform. The bits of the keys go in the order of the bench; the
hash key of the data tag is the first `a` bits, then one unread bit, the hash key of the round
is `b` bits, one more unread bit, `p` masks of `w` bits, the remaining `rest` bits are unused.
If the lengths agree, each secret is obtained from exactly `2^(rest + 2)` sets of keys. -/
theorem cut_uniform_bench (ns : List Nat) (a b p rest : Nat)
    (fit : ns.length * d = a + (1 + (b + (1 + (p * w + rest))))) :
    Uniform ns a b p (cutDB (d := d) a) (cutKB a b) (cutPB (w := w) a b p) (2^(rest + 2)) := by
  intro F
  show cellsSum (fun _ : Nat => words d) ns (fun ys =>
    (fun l => F (l.take a) (((l.drop a).drop 1).take b)
      (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))) (bitsBE ys)) = _
  rw [keys_bitsBE ns (fun l => F (l.take a) (((l.drop a).drop 1).take b)
      (poolBE w p ((((l.drop a).drop 1).drop b).drop 1))), fit,
    lists_take a (1 + (b + (1 + (p * w + rest))))
      (fun x y => F x ((y.drop 1).take b) (poolBE w p (((y.drop 1).drop b).drop 1))),
    ← mass_scale_left]
  refine mass_congr _ (fun x => ?_)
  rw [lists_skip (b + (1 + (p * w + rest)))
      (fun z => F x (z.take b) (poolBE w p ((z.drop b).drop 1))),
    lists_take b (1 + (p * w + rest)) (fun k z => F x k (poolBE w p (z.drop 1))),
    ← mass_scale_left, ← mass_scale_left]
  refine mass_congr _ (fun k => ?_)
  rw [lists_skip (p * w + rest) (fun u => F x k (poolBE w p u)),
    lists_poolBE w rest p (fun pool => F x k pool), Nat.pow_add,
    show (2 : Nat)^2 = 2 * 2 from rfl]
  ac_rfl

/-- The length condition for the layout of the bench `IC-PILOT-3` is satisfiable: three pieces
of 8192 bits hold the hash key of the data tag (8255 bits), an unread bit, the hash key of the
round (8511 bits), an unread bit and eight masks of 64 bits, exactly 2160 bytes, and 7296 bits
remain. -/
theorem pilot3_bench_fit :
    3 * (8 * (1023+1)) =
      tagKeyBits 1023 63 + (1 + (roundKeyBits 1023 63 + (1 + (8 * (63+1) + 7296)))) := by
  decide

theorem pilot3_bench_bytes :
    tagKeyBits 1023 63 + 1 + (roundKeyBits 1023 63 + 1) + 8 * (63+1) = 8 * 2160 := by
  decide

end Bytes

/-! ## The two-session theorem for the rule and the layout of the bench -/

section Device

variable {m m2 : Nat}

/-- The two-session theorem for `IC-PILOT-3` with the selection rule and the byte layout of the
bench.

The game is as in `Chain.toeplitz_chain`. The strategy of the first session is any `P0` into
which the places of masks and the key supply are written (`annotate R tk P0`). The keys of the
second session are chosen by the rule of the bench (`selBench p R 3`, where `p` is the number of
initial masks of the first session; on the bench `p = 8`): the three data keys with the
smallest names of the bench (`benchNames`) among those that Alice's device holds unused, in the
order of names, if she has a fourth for the ticket and both its copies are in place. The secret
of the second session is cut as the bench cuts it (`cutDB`, `cutKB`, `cutPB`): the bits of the
pad parts in a row, in each the high bit first, the hash key of the data tag is 8255 bits, one
bit is not read, the hash key of the round is 8511 bits, one bit is not read, then eight masks
of 64 bits, the high bit of each first; this is exactly the first 2160 bytes
(`pilot3_bench_bytes`). The candidates are the piece numbers `0, …, R - 1`.

Statement. The fraction of "yes" in the first world is not greater than the fraction in the
second plus `(48r + 8q + 19r₂ + 3q₂) / 2^64`, where `r`, `q` are the bounds of the strategy of
the first session, `r₂`, `q₂` those of the second. The inequality is one-sided; the converse is
the same theorem with the worlds swapped, for a bounded `A1`.

The conditions are as in `Chain.pilot3_two`, with `t = 3`, eight masks of the second session and
without the condition on lengths: it holds (`pilot3_bench_fit`). Plus `3 ≤ R` and `r ≤ R`. The
condition `r ≤ R` is not used in the proof: it is written so that the statement refers to a
game in which the steps with names are only records in the log (under it the number of pieces
is at most `R` at every step: `Fits`, `cells_bound`, `check_beyond`).

This is a statement about a rule that reads the log. The same with the rule of the device by its
ledger and names of `Devices.lean` is `Rule.pilot3_ledger`; for two routes and for tags of 128
bits, `Rule.pilot4_ledger` and `Rule.pilot5_ledger`. What is absent both here and there: the
steps of the ticket, the receipt, the cancellation and two closings; a session in which data
go in both directions (in the game Alice sends under every piece); statements about the
program of the bench, that it reads its bytes as recorded here, which is checked by the vectors
`pilot/vectors-rollover.json`. -/
theorem pilot3_device (codes0 codes1 : List (BitVec (8 * (1023+1))))
    (hlen : codes0.length = codes1.length) (R : Nat) (hR3 : 3 ≤ R) (p : Nat)
    (tk : Nat → Bool) {e r q : Nat} (_fits : r ≤ R)
    (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom codes1.length P0)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (same : SameShape codesB0 codesB1)
    (M : Nat) (T : Log 1023 63 m → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ, (P2 ℓ).Incomplete) (d0 : ∀ ℓ kd, Bounded M (D0 ℓ kd))
    (d1 : ∀ ℓ kd, Bounded M (D1 ℓ kd)) (Rf : Log 1023 63 m → Nat)
    (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
        (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes0 (List.range R)
        (fun kd => splitLeaf (A0 kd)
          (chainLeaf (List.range R) 3 (selBench p R 3) (second (cutDB (tagKeyBits 1023 63))
            (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
            (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB0 M T D0 8 P2) Rf))
        (secondSize 1023 63 m2 M e2) C0 p (annotate R tk P0) ≤
      2^64 * chainCount (pubDataKeys 1023 (63+1)) (Toeplitz.hash (63+1))
          (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) codes1 (List.range R)
          (fun kd => splitLeaf (A1 kd)
            (chainLeaf (List.range R) 3 (selBench p R 3) (second (cutDB (tagKeyBits 1023 63))
              (cutKB (tagKeyBits 1023 63) (roundKeyBits 1023 63))
              (cutPB (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8) codesB1 M T D1 8 P2) Rf))
          (secondSize 1023 63 m2 M e2) C1 p (annotate R tk P0) +
        (2 * (19 * r + 3 * q) + 2 * (5 * r + q) + (19 * r2 + 3 * q2)) *
          (secondSize 1023 63 m2 M e2 * stageTotal 1023 63 m p e) :=
  toeplitz_chain (s := 1023) (w := 63) codes0 codes1 hlen (List.range R) List.nodup_range 3
    (R - 3) (by rw [List.length_range]; omega) (selBench p R 3) (List.range 3) List.length_range
    p (annotate R tk P0) (annotate_incomplete R tk P0 inc)
    (annotate_skipsFrom R tk codes1.length P0 sk)
    8 _ _ _ (2^(7296 + 2))
    (cut_uniform_bench (List.range 3) (tagKeyBits 1023 63) (roundKeyBits 1023 63) 8 7296
      (by rw [List.length_range]; exact pilot3_bench_fit))
    codesB0 codesB1 same M T D0 D1 P2 inc2 d0 d1 Rf hR A0 A1 a0 C0 C1 b0 b1

end Device

/-! ## Sanity check of the definitions on small parameters -/

section Small

/-- A record of the delivery of an attempt: accepted, the confirmation arrived. -/
def landed : Event 8 0 0 1 0 := .inl ⟨(Veil.noObs _ 1, 0, true), none, true⟩

/-- A record of a packet under the reserved index 9 with the number `i` in the first part. -/
def noted (i : Nat) : Event 8 0 0 1 0 := .inr (.checked 9 (BitVec.ofNat 8 i, 0) false)

/-- A log of two deliveries with the written-in places of masks 5 and 2, from new to old: both
attempts are accepted, for both Alice's ledger issued a key (the two upper records). -/
def log0 : List (Event 8 0 0 1 0) :=
  [noted 2, noted 5, noted 2, landed, noted 5, landed]

/-- A log of four deliveries, from new to old: attempts under the masks at the places 1, 0, 2
and 4, all accepted, for all the ledger issued a key (the four upper records). With two initial
masks (names 2 and 3) the attempt under the name 3 is delivered first, then under the name 2;
the masks after them stand at the places 2, 3 (names 6, 7) and 4, 5 (names 4, 5). The third
attempt is under the place 2 (name 6), the fourth under the place 4 (name 4): by place the third
piece is before the fourth, by name after it. -/
def log1 : List (Event 8 0 0 1 0) :=
  [noted 4, noted 2, noted 0, noted 1,
   noted 4, landed, noted 2, landed, noted 0, landed, noted 1, landed]

/-- The same log without the key issue for the attempt under the place 0 (piece 1, name 2):
Alice's device did not process the answer to it. -/
def log2 : List (Event 8 0 0 1 0) :=
  [noted 4, noted 2, noted 1,
   noted 4, landed, noted 2, landed, noted 0, landed, noted 1, landed]

/-- The count of the two-session game on the small parameters of `Supply.many_counts` with the
rule of the bench: the places of masks are written into the strategy (`annotate 2`), there is
one initial mask, one key with the smallest name is taken, the second is for the ticket; the
second stage counts the ones among the keys taken. -/
def bench0 : Nat :=
  chainCount [()] (fun (_ : Unit) (_ : BitVec 1) => (0 : BitVec 0)) [()]
    (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (0 + 0))) => (0 : BitVec 0)) [] (List.range 2)
    (fun _ => chainLeaf (List.range 2) 1 (selBench 1 2 1) (fun _ ys => onesOf ys)
      (fun _ => 0)) 2
    (fun _ _ => mute) 1 (annotate 2 (fun _ => false) twoRounds)

end Small

section SmallCounts

/-- The definitions are not empty.

* By the log `log0` the places of masks are 5 and 2, for both attempts the key is issued; with
  eight initial masks these are the bench names 13 and 10; the rule of the bench with one key
  takes the piece 1 (name 10) and leaves the piece 0 for the ticket.
* By the log `log1` the places of masks are 1, 0, 2, 4; with two initial masks the names of the
  pieces are 3, 2, 6, 4. The rule with three keys takes the pieces 1, 0, 3 (names 2, 3, 4) and
  leaves the piece 2 (name 6) for the ticket. Sorting by place would have given the pieces
  1, 0, 2: the order by place and by name diverge.
* By the log `log2` the key of the piece 1 (name 2) is not issued to the device although the
  confirmation arrived. The rule with two keys takes the pieces 0 and 3 (names 3 and 4), the
  ticket is under the piece 2; the rule with three keys takes nothing: three keys are issued,
  and four are needed.
* In the game on small parameters with written-in places (two honest attempts under the masks at
  the places 0 and 1, names 1 and 2) the rule takes the piece 0; the sum over 16 variants of the
  ones among one key taken is 8.
* The cutting of the bench on small parameters: two keys of four bits, the hash key of the data
  tag is two bits, a skip, the hash key of the round is one bit, a skip, a mask of two bits,
  high first: the bits `1011 0110` give the keys `10` and `1` and the mask `11`.

Only the numbers and the lists are proved; the explanations are a reading. -/
theorem transfer_counts :
    slotList log0 = [5, 2] ∧ confList 9 log0 = [2, 5] ∧ benchNames 8 [5, 2] = [13, 10] ∧
      selBench 8 9 1 log0 = [1] ∧
      slotList log1 = [1, 0, 2, 4] ∧ benchNames 2 [1, 0, 2, 4] = [3, 2, 6, 4] ∧
      selBench 2 9 3 log1 = [1, 0, 3] ∧
      confList 9 log2 = [4, 2, 1] ∧ selBench 2 9 2 log2 = [0, 3] ∧ selBench 2 9 3 log2 = [] ∧
      bench0 = 8 ∧
      cutDB 2 [0b1011#4, 0b0110#4] = [true, false] ∧
      cutKB 2 1 [0b1011#4, 0b0110#4] = [true] ∧
      cutPB (w := 2) 2 1 1 [0b1011#4, 0b0110#4] = [(some 0b11#2, some 0b11#2)] := by
  decide +kernel

end SmallCounts

end Transfer
end Retry
