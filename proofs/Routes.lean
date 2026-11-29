import LateAcc

set_option autoImplicit false

/-!
# Choosing the routes to read by what has already been read

Question. In the strategies `Veil.VPlan` the adversary names the set of routes of an attempt to
read when it sends the attempt, before it has read anything of it (step `start i taps …`). An
adversary that reads routes one at a time and picks the next one by what it has already read is
not expressed by those strategies. Here such strategies are defined, and it is proved that their
count of the game equals the count of an ordinary strategy, provided that the continuation after
a stop reads neither the rest of the strategy nor the attempts in flight (`Flat`). Everything
said here concerns the model; for the code of the bench it is not a claim.

## Strategies and the game

`XPlan` is the type of strategies in which the sending step has the form
`start i n rule next refused`. The adversary reads `n` routes of the attempt, one at a time. The
rule `rule`, given what has already been read (the key packets and tag shares on the routes
read), names the next route among those not yet read. The rest of the strategy `next` receives
what was read in reading order; which routes were read, it computes from the rule and from what
was read (`path`). The other steps are those of `VPlan`.

`veilQ` is the game `Adaptive.veilT` for such strategies. There are two differences. At the
sending step the rest of the strategy receives what the rule read (`reads`), while the table of
attempts in flight records the routes that were actually read (`marks`). At the stop point
the continuation receives the rest of the strategy in its translation `tr`; therefore the game
`veilQ` is meaningful for continuations that do not read the rest of the strategy (`Flat`), and
only for them is anything proved here.

## What is proved

* `probe_exact`, `probe_game`: the count of the game of the strategy `A` equals the count of the
  game `Adaptive.veilT` of the ordinary strategy `tr A`, for every hash key, every stock of
  masks, any state and attempts in flight, any block-picking rule (stream, device, device that
  composes the blocks itself) and any leaf payoff. There is one condition: the continuation
  after a stop reads neither the rest of the strategy nor the attempts in flight (`Flat`).
* `tr` is the translation: it reads the first `n` routes in a row; the bounds `e`, `r`, `q` are
  the same (they are part of the result type). `tr_incomplete`: if at most `m` routes are read
  in every sending, then the translation satisfies the condition `VPlan.Incomplete` of the
  earlier theorems.
* Where this comes from. `reads_front`: a permutation of the routes is a one-to-one replacement
  of the lists of packets and tag shares that preserves their sums; therefore reading by the
  rule can be replaced by reading the first routes. `veilT_rearr`: the game does not tell the
  names of the routes apart, since the key and the tag enter it as sums over the routes, and the
  edits of the adversary are permuted together with the routes.
* `tr_annotate`, `reserved_tr`, `skipsFrom_tr`: the annotation `Transfer.annotate` and the
  conditions on the strategy from the theorems on sessions with a rollover (`Reserved`,
  `SkipsFrom`) carry over to the translation. Hence a theorem about the game `veilT` or `veilG`
  that holds for any ordinary strategy with these conditions applies to the strategy `tr A`.
* `flat_allCont`, `flat_noCont`, `flat_stopX`, `flat_sumCont`, `flat_afterMark`, `flat_after`,
  `flat_afters`: the condition `Flat` for the continuations that occur in these theorems. It
  holds for the named continuations and is preserved by sums and wrappers if it holds for the
  summands. The estimate carries over to the game `veilQ` of the strategy `A` itself when the
  continuations of the theorem satisfy `Flat`; for continuations given as a parameter of a
  theorem this is a separate premise (like `f0`, `f1` in `probe_carry_sec`).
* Three such applications are written out: `probe_last_bad`, a bad outcome of the last session,
  `11r + 2q`; `probe_carry_sec`, the comparison of two worlds in the last session, `19r + 3q`;
  `probe_device_bad`, a bad outcome of a session with a rollover in which the device seals the
  ticket, `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`. The numbers are those of the
  earlier theorems.
* `probe_counts` is an example on small parameters and at the boundary of the condition on the
  routes read.

## What the definition does not give the adversary

* All readings of an attempt happen when it is sent. A strategy in `XPlan` cannot read one more
  route later, by Bob's answer, by other attempts, or by the course of the game after the
  sending.
* The rule names a route among the unread ones: there is no repeated reading of a route already
  read. An explanation, not a theorem: a repeated reading would give a value that the adversary
  already has.
* The number of readings `n` is named in the sending step and is the same whatever is read: the
  strategy cannot stop earlier depending on what it has read. An explanation, not a theorem: a
  strategy that needed less may leave the rest unused; the marks of the routes read are then
  different. If `n` exceeds the number of routes, all routes are read.
* A route is read whole: the key packet and the tag share together, as in `VPlan`.
* The rule is a function of what was read: the adversary has no randomness of its own, as in
  `VPlan`.
* In the theorems the continuation after a stop reads neither the rest of the strategy nor the
  attempts in flight (`Flat`). The leaf payoffs are arbitrary.

## What is not here

* Games with a late answer (`Late.veilL`, `LateAcc.veilA`) for strategies that choose routes.
  Such a game is defined later, in `Joint.lean`, where the record of what was read for such
  strategies is also given.
* The remaining theorems on sessions, written out separately for such strategies: three
  corollaries are written out. For theorems with a strategy `Transfer.annotate R tk P` there are
  lemmas that carry the conditions over. For strategies with a record of what was read
  (`Recall.record`) and for the types of chains of sessions there are no such lemmas.
* Comparisons of two worlds for continuations after a stop that read the rest of the strategy or
  the attempts in flight.
* A proof that every ordinary strategy is written by a strategy in `XPlan` with the same count.
  It is not needed: the earlier theorems remain valid for ordinary strategies.
-/

namespace Retry
namespace Routes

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
open Retry.Adaptive (veilT)

/-! ## Permuting routes on lists -/

section Tapes

variable {T : Type}

/-- Take the element number `ρ` out of a list; the others keep their order. An index past the
end of the list means the last element. -/
def extract : {j : Nat} → Nat → Tape T (j+1) → T × Tape T j
  | 0, _, .cons x .nil => (x, .nil)
  | _+1, 0, .cons x rest => (x, rest)
  | _+1, ρ+1, .cons x rest => ((extract ρ rest).1, .cons x (extract ρ rest).2)

/-- Insert an element into a list at place `ρ`; a place past the end of the list means the
end. -/
def insertAt : {j : Nat} → Nat → T → Tape T j → Tape T (j+1)
  | 0, _, x, .nil => .cons x .nil
  | _+1, 0, x, t => .cons x t
  | _+1, ρ+1, x, .cons y rest => .cons y (insertAt ρ x rest)

theorem extract_one (ρ : Nat) (x : T) : extract ρ (.cons x .nil) = (x, .nil) := by
  cases ρ <;> rfl

theorem insert_nil (ρ : Nat) (x : T) : insertAt ρ x .nil = .cons x .nil := by
  cases ρ <;> rfl

theorem extract_insert : ∀ {j : Nat} (ρ : Nat) (x : T) (t : Tape T j),
    extract ρ (insertAt ρ x t) = (x, t)
  | 0, ρ, x, .nil => by rw [insert_nil, extract_one]
  | _+1, 0, _, _ => rfl
  | _+1, ρ+1, x, .cons y rest => by
    show ((extract ρ (insertAt ρ x rest)).1, Tape.cons y (extract ρ (insertAt ρ x rest)).2) =
      (x, Tape.cons y rest)
    rw [extract_insert ρ x rest]

theorem insert_extract : ∀ {j : Nat} (ρ : Nat) (t : Tape T (j+1)),
    insertAt ρ (extract ρ t).1 (extract ρ t).2 = t
  | 0, ρ, .cons x .nil => by
    rw [extract_one]
    exact insert_nil ρ x
  | _+1, 0, .cons _ _ => rfl
  | _+1, ρ+1, .cons x rest => by
    show Tape.cons x (insertAt ρ (extract ρ rest).1 (extract ρ rest).2) = Tape.cons x rest
    rw [insert_extract ρ rest]

theorem insert_zero : ∀ {j : Nat} (x : T) (t : Tape T j), insertAt 0 x t = .cons x t
  | 0, _, .nil => rfl
  | _+1, _, _ => rfl

/-- Sum over lists of length `j + 1`: first the element at place `ρ`, then the others. -/
theorem mass_insert (xs : List T) : ∀ {j : Nat} (ρ : Nat) (F : Tape T (j+1) → Nat),
    mass (tapes xs (j+1)) F =
      mass xs (fun x => mass (tapes xs j) (fun t => F (insertAt ρ x t)))
  | 0, _, F => by
    rw [mass_tapes]
    apply mass_congr
    intro x
    rw [mass_tapes_zero, mass_tapes_zero, insert_nil]
  | _+1, 0, F => mass_tapes xs _ F
  | j+1, ρ+1, F => by
    rw [mass_tapes]
    have e : ∀ y : T, mass (tapes xs (j+1)) (fun rest => F (.cons y rest)) =
        mass xs (fun x => mass (tapes xs j) (fun t => F (.cons y (insertAt ρ x t)))) :=
      fun y => mass_insert xs ρ (fun rest => F (.cons y rest))
    rw [mass_congr _ e, mass_swap]
    apply mass_congr
    intro x
    rw [mass_tapes]
    rfl

/-- The same for a pair of lists. -/
theorem mass2_insert {U : Type} (xs : List T) (ys : List U) {j : Nat} (ρ : Nat)
    (F : Tape T (j+1) → Tape U (j+1) → Nat) :
    mass (tapes xs (j+1)) (fun P => mass (tapes ys (j+1)) (fun τ => F P τ)) =
      mass xs (fun x => mass ys (fun y => mass (tapes xs j) (fun P' =>
        mass (tapes ys j) (fun τ' => F (insertAt ρ x P') (insertAt ρ y τ'))))) := by
  rw [mass_insert xs ρ]
  apply mass_congr
  intro x
  have e : ∀ P' : Tape T j, mass (tapes ys (j+1)) (fun τ => F (insertAt ρ x P') τ) =
      mass ys (fun y => mass (tapes ys j) (fun τ' => F (insertAt ρ x P') (insertAt ρ y τ'))) :=
    fun P' => mass_insert ys ρ (fun τ => F (insertAt ρ x P') τ)
  rw [mass_congr _ e, mass_swap]

/-- The list whose elements are returned to the places named by a list: the first element to
place `ρs[0]` among all, the second to place `ρs[1]` among the remaining ones, and so on. -/
def unarr : {j : Nat} → List Nat → Tape T j → Tape T j
  | _, [], t => t
  | 0, _ :: _, .nil => .nil
  | _+1, ρ :: rest, .cons x t => insertAt ρ x (unarr rest t)

/-- The inverse permutation: the elements from the named places are gathered at the start of
the list in order. -/
def arr : {j : Nat} → List Nat → Tape T j → Tape T j
  | _, [], t => t
  | 0, _ :: _, .nil => .nil
  | _+1, ρ :: rest, t => .cons (extract ρ t).1 (arr rest (extract ρ t).2)

end Tapes

section Sums

variable {L : Nat}

theorem combine_insert : ∀ {j : Nat} (ρ : Nat) (x : BitVec L) (t : Tape (BitVec L) j),
    combine (insertAt ρ x t) = x ^^^ combine t
  | 0, ρ, x, .nil => by
    rw [insert_nil]
    rfl
  | _+1, 0, _, _ => rfl
  | _+1, ρ+1, x, .cons y rest => by
    show y ^^^ combine (insertAt ρ x rest) = x ^^^ (y ^^^ combine rest)
    rw [combine_insert ρ x rest, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm y x]

theorem deliver_insert : ∀ {j : Nat} (ρ : Nat) (e : Edit L) (es : Tape (Edit L) j) (p : BitVec L)
    (ps : Tape (BitVec L) j),
    deliver (insertAt ρ e es) (insertAt ρ p ps) = insertAt ρ (e.apply p) (deliver es ps)
  | 0, ρ, e, .nil, p, .nil => by
    rw [insert_nil, insert_nil]
    exact (insert_nil ρ (e.apply p)).symm
  | _+1, 0, _, _, _, _ => rfl
  | _+1, ρ+1, e, .cons e0 es, p, .cons p0 ps => by
    show Tape.cons (e0.apply p0) (deliver (insertAt ρ e es) (insertAt ρ p ps)) =
      Tape.cons (e0.apply p0) (insertAt ρ (e.apply p) (deliver es ps))
    rw [deliver_insert ρ e es p ps]

/-- The sum of the packets does not depend on the order of the routes. -/
theorem combine_unarr : ∀ {j : Nat} (ρs : List Nat) (t : Tape (BitVec L) j),
    combine (unarr ρs t) = combine t
  | _, [], _ => rfl
  | 0, _ :: _, .nil => rfl
  | _+1, ρ :: rest, .cons x t => by
    show combine (insertAt ρ x (unarr rest t)) = x ^^^ combine t
    rw [combine_insert, combine_unarr rest t]

/-- Edits permuted together with the packets give the receiver the same sum. -/
theorem deliver_unarr : ∀ {j : Nat} (ρs : List Nat) (es : Tape (Edit L) j)
    (t : Tape (BitVec L) j),
    combine (deliver es (unarr ρs t)) = combine (deliver (arr ρs es) t)
  | _, [], _, _ => rfl
  | 0, _ :: _, .nil, .nil => rfl
  | j+1, ρ :: rest, es, .cons x t => by
    have he : es = insertAt ρ (extract ρ es).1 (extract ρ es).2 := (insert_extract ρ es).symm
    show combine (deliver es (insertAt ρ x (unarr rest t))) =
      (extract ρ es).1.apply x ^^^ combine (deliver (arr rest (extract ρ es).2) t)
    rw [← deliver_unarr rest (extract ρ es).2 t]
    conv => lhs; rw [he]
    rw [deliver_insert, combine_insert]

theorem xor_back (y a : BitVec L) : a = (y ^^^ a) ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases y.getLsbD i <;> cases a.getLsbD i <;> rfl

theorem xor_forth (y b : BitVec L) : y ^^^ (b ^^^ y) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases y.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem ite_xor_move (y a b : BitVec L) (u v : Nat) :
    (if y ^^^ a = b then u else v) = (if a = b ^^^ y then u else v) := by
  by_cases h : y ^^^ a = b
  · have h2 : a = b ^^^ y := by
      rw [← h]
      exact xor_back y a
    rw [ite_eq_left h, ite_eq_left h2]
  · have h2 : ¬ a = b ^^^ y := by
      intro e
      apply h
      rw [e]
      exact xor_forth y b
    rw [ite_eq_right h, ite_eq_right h2]

end Sums

/-! ## Reading routes by a rule -/

section Reads

variable {L w : Nat}

/-- What the adversary read in one attempt, in reading order: on each route read, the key
packet and the tag share. -/
abbrev Seen (L w : Nat) : Type := List (BitVec L × BitVec w)

/-- Reading by a rule. The rule `rule`, given what has already been read, names the next
route: its index among the routes not yet read, in order. There are `n` readings; the result is
what was read, in reading order. An index past the end means the last of the unread routes; if
the routes run out, reading stops. -/
def reads : (n : Nat) → (Seen L w → Nat) → {j : Nat} → Tape (BitVec L) j → Tape (BitVec w) j →
    Seen L w
  | 0, _, _, _, _ => []
  | _+1, _, 0, .nil, .nil => []
  | n+1, rule, _+1, P, τ =>
    ((extract (rule []) P).1, (extract (rule []) τ).1) ::
      reads n (fun vs => rule (((extract (rule []) P).1, (extract (rule []) τ).1) :: vs))
        (extract (rule []) P).2 (extract (rule []) τ).2

/-- Reading the first `n` routes in a row. -/
def front : (n : Nat) → {j : Nat} → Tape (BitVec L) j → Tape (BitVec w) j → Seen L w
  | 0, _, _, _ => []
  | _+1, 0, .nil, .nil => []
  | n+1, _+1, .cons p ps, .cons t ts => (p, t) :: front n ps ts

/-- The indices that the rule names for the given reading, one per reading: each index is
among the routes still unread at that reading. -/
def path : (n : Nat) → (Seen L w → Nat) → Seen L w → List Nat
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, rule, v :: vs => rule [] :: path n (fun us => rule (v :: us)) vs

theorem reads_insert (n : Nat) (rule : Seen L w → Nat) {j : Nat} (x : BitVec L) (y : BitVec w)
    (P : Tape (BitVec L) j) (τ : Tape (BitVec w) j) :
    reads (n+1) rule (insertAt (rule []) x P) (insertAt (rule []) y τ) =
      (x, y) :: reads n (fun vs => rule ((x, y) :: vs)) P τ := by
  rw [reads, extract_insert, extract_insert]

/-- The main equality on reading by a rule. The lists of packets and tag shares are tied only
by the sum (`combine τ = tg (combine P)`). The sum of any quantity depending on what was read by
the rule and on the lists themselves equals the sum of the same quantity in which the first `n`
routes are read in a row and the lists are permuted so that what was read stands at the places
named by the rule. -/
theorem reads_front : ∀ (n : Nat) (rule : Seen L w → Nat) {j : Nat} (tg : BitVec L → BitVec w)
    (H : Seen L w → Tape (BitVec L) j → Tape (BitVec w) j → Nat),
    mass (tapes (words L) j) (fun P => mass (tapes (words w) j) (fun τ =>
        if combine τ = tg (combine P) then H (reads n rule P τ) P τ else 0)) =
      mass (tapes (words L) j) (fun P => mass (tapes (words w) j) (fun τ =>
        if combine τ = tg (combine P) then
          H (front n P τ) (unarr (path n rule (front n P τ)) P)
            (unarr (path n rule (front n P τ)) τ)
        else 0))
  | 0, _, _, _, _ => rfl
  | _+1, _, 0, _, _ => by
    rw [mass_tapes_zero, mass_tapes_zero, mass_tapes_zero, mass_tapes_zero]
    rfl
  | n+1, rule, j+1, tg, H => by
    rw [mass2_insert (words L) (words w) (rule []), mass2_insert (words L) (words w) 0]
    apply mass_congr
    intro x
    apply mass_congr
    intro y
    have ih := reads_front n (fun vs => rule ((x, y) :: vs)) (fun κ => tg (x ^^^ κ) ^^^ y)
      (fun vals U V => H ((x, y) :: vals) (insertAt (rule []) x U) (insertAt (rule []) y V))
    have l1 : mass (tapes (words L) j) (fun P' => mass (tapes (words w) j) (fun τ' =>
          if combine (insertAt (rule []) y τ') = tg (combine (insertAt (rule []) x P')) then
            H (reads (n+1) rule (insertAt (rule []) x P') (insertAt (rule []) y τ'))
              (insertAt (rule []) x P') (insertAt (rule []) y τ')
          else 0)) =
        mass (tapes (words L) j) (fun P' => mass (tapes (words w) j) (fun τ' =>
          if combine τ' = tg (x ^^^ combine P') ^^^ y then
            H ((x, y) :: reads n (fun vs => rule ((x, y) :: vs)) P' τ')
              (insertAt (rule []) x P') (insertAt (rule []) y τ')
          else 0)) := by
      apply mass_congr
      intro P'
      apply mass_congr
      intro τ'
      rw [reads_insert, combine_insert, combine_insert, ite_xor_move]
    have r1 : mass (tapes (words L) j) (fun P' => mass (tapes (words w) j) (fun τ' =>
          if combine (insertAt 0 y τ') = tg (combine (insertAt 0 x P')) then
            H (front (n+1) (insertAt 0 x P') (insertAt 0 y τ'))
              (unarr (path (n+1) rule (front (n+1) (insertAt 0 x P') (insertAt 0 y τ')))
                (insertAt 0 x P'))
              (unarr (path (n+1) rule (front (n+1) (insertAt 0 x P') (insertAt 0 y τ')))
                (insertAt 0 y τ'))
          else 0)) =
        mass (tapes (words L) j) (fun P' => mass (tapes (words w) j) (fun τ' =>
          if combine τ' = tg (x ^^^ combine P') ^^^ y then
            H ((x, y) :: front n P' τ')
              (insertAt (rule []) x
                (unarr (path n (fun vs => rule ((x, y) :: vs)) (front n P' τ')) P'))
              (insertAt (rule []) y
                (unarr (path n (fun vs => rule ((x, y) :: vs)) (front n P' τ')) τ'))
          else 0)) := by
      apply mass_congr
      intro P'
      apply mass_congr
      intro τ'
      rw [insert_zero, insert_zero]
      show (if y ^^^ combine τ' = tg (x ^^^ combine P') then _ else 0) = _
      rw [ite_xor_move]
      rfl
    rw [l1, r1]
    exact ih

end Reads

/-! ## The game does not tell route names apart -/

section Sym

variable {K : Type} {d v w c m : Nat}

/-- The continuation after a stop reads neither the rest of the strategy nor the attempts in
flight: its count does not depend on them. On the stop step and on the rest of the state of
the game (the number of sendings left, the hash key, the ledger, the memo, the lists of
attempts, the observer's records, the state of the game with data, the receiver's history and the
stock of masks) it depends arbitrarily. -/
def Flat (Cf : Cont K d v w c m) : Prop :=
  ∀ (e r q : Nat) (stop : StopAt d v w c) (k : K) (s : Sys) (mm : Memo) (air lost : List Nat)
    (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (Q Q' : VPlan d v w c m e r q)
    (pool : List (MCell w)) (fl fl' : VFlights (((d + v) + c) + (w + w)) w m),
    Cf e stop k s mm air lost g st hist Q pool fl =
      Cf e stop k s mm air lost g st hist Q' pool fl'

/-- A strategy in which the edits of the attempt `i` in flight are permuted by the list `ρs`
(`arr`): first comes the edit from place `ρs[0]`, second the edit from place `ρs[1]` among the
remaining ones, and so on; the others keep their former order. The permutation acts until this
attempt is delivered or until a new sending under the same number: after them the strategy is
the former one. In the branches where no delivery or sending happened (`absent`, `refused`) the
permutation continues. -/
def rearr (ρs : List Nat) (i : Nat) :
    {e r q : Nat} → VPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next => .send n j (fun p => rearr ρs i (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => rearr ρs i (next ok))
  | _, _, _, .start j taps next refused =>
    if j = i then .start j taps next (rearr ρs i refused)
    else .start j taps (fun ko to => rearr ρs i (next ko to)) (rearr ρs i refused)
  | _, _, _, .land j edits tagEdits echo next absent =>
    if j = i then .land j (arr ρs edits) (arr ρs tagEdits) echo next (rearr ρs i absent)
    else .land j edits tagEdits echo (fun acc rp => rearr ρs i (next acc rp))
      (rearr ρs i absent)
  | _, _, _, .early j z next => .early j z (rearr ρs i next)
  | _, _, _, .confirm j next => .confirm j (fun b => rearr ρs i (next b))
  | _, _, _, .restartA next => .restartA (rearr ρs i next)
  | _, _, _, .restartB next => .restartB (rearr ρs i next)
  | _, _, _, .solo j key tg next => .solo j key tg (rearr ρs i next)

/-- The attempt `fA` is the attempt `fB` with permuted routes: its packets and tag shares are
returned to places by the list `ρs`. The mask and the marks of the routes read are arbitrary. -/
def Rel {L : Nat} (ρs : List Nat) (fA fB : VFlight L w m) : Prop :=
  fA.packets = unarr ρs fB.packets ∧ fA.tags = unarr ρs fB.tags

theorem key_same {L : Nat} (ρs : List Nat) (fA fB : VFlight L w m) (hr : Rel ρs fA fB) :
    combine fA.packets = combine fB.packets := by
  rw [hr.1, combine_unarr]

theorem acc_same {L : Nat} (hash : K → BitVec L → BitVec w) (k : K) (ob : Option (BitVec w))
    (ρs : List Nat) (fA fB : VFlight L w m) (hr : Rel ρs fA fB)
    (edits : Tape (Edit L) (m+1)) (tagEdits : Tape (Edit w) (m+1)) :
    vAcc hash k ob fA edits tagEdits = vAcc hash k ob fB (arr ρs edits) (arr ρs tagEdits) := by
  cases ob with
  | none => rfl
  | some b =>
    show decide (tag (hash k) b (combine (deliver edits fA.packets)) =
        combine (deliver tagEdits fA.tags)) =
      decide (tag (hash k) b (combine (deliver (arr ρs edits) fB.packets)) =
        combine (deliver (arr ρs tagEdits) fB.tags))
    rw [hr.1, hr.2, deliver_unarr, deliver_unarr]

theorem their_same {L : Nat} (hash : K → BitVec L → BitVec w) (k : K) (ob : Option (BitVec w))
    (ρs : List Nat) (fA fB : VFlight L w m) (hr : Rel ρs fA fB)
    (edits : Tape (Edit L) (m+1)) (tagEdits : Tape (Edit w) (m+1)) :
    vTheir hash k ob fA edits tagEdits =
      vTheir hash k ob fB (arr ρs edits) (arr ρs tagEdits) := by
  unfold vTheir
  rw [acc_same hash k ob ρs fA fB hr edits tagEdits, key_same ρs fA fB hr]
  have e : combine (deliver edits fA.packets) = combine (deliver (arr ρs edits) fB.packets) := by
    rw [hr.1, deliver_unarr]
  rw [e]

/-- The count of the game does not change if the routes of an attempt in flight are permuted
together with the edits that the strategy names for it. This holds for any state, stock and other
attempts in flight, for any leaf payoff, and for a continuation after a stop that reads neither
the rest of the strategy nor the attempts in flight (`Flat`). The marks of the routes read may
differ between the two attempts: after the sending only the continuation after a stop receives
them, and it does not read the attempts in flight. -/
theorem veilT_rearr (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (hF : Flat Cf) (k : K) (i : Nat)
    (ρs : List Nat)
    (fA fB : VFlight (((d + v) + c) + (w + w)) w m) (hr : Rel ρs fA fB) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilT hash h txt Lf Cf k s mm air lost g st hist Q pool
          (Defer.upd fl i (some fA)) =
        veilT hash h txt Lf Cf k s mm air lost g st hist (rearr ρs i Q) pool
          (Defer.upd fl i (some fB))
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    refine Late.feed_same _ _ _ _ _ (fun x => ?_)
      (veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr (next (0, 0)) s mm air lost g st hist pool
        fl)
    split
    · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr (next (0, 0)) s mm air lost g st hist
        pool fl
    · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr _ s mm air lost g _ _ pool fl
  | _, _, _, .start j taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    by_cases hj : j = i
    · rw [rearr, ite_eq_left hj]
      simp only [veilT]
      split
      · rw [hj]
        simp only [Defer.upd_idem]
      · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr refused s mm air lost g st hist
          pool fl
    · rw [rearr, ite_eq_right hj]
      simp only [veilT]
      split
      · refine Late.feed_same _ _ _ _ _ (fun a => ?_) rfl
        refine mass_congr _ (fun P => ?_)
        refine mass_congr _ (fun sm => ?_)
        rw [Defer.upd_comm fl i j (some fA) _ (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some fB) _ (fun hh => hj hh.symm)]
        exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr _ s mm (j :: air) lost g st hist _
          _
      · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr refused s mm air lost g st hist
          pool fl
  | _, _, _, .land j edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    by_cases hj : j = i
    · rw [rearr, ite_eq_left hj]
      simp only [veilT]
      split
      · rw [hj, Defer.upd_same, Defer.upd_same]
        simp only [feed]
        rw [acc_same hash k _ ρs fA fB hr edits tagEdits,
          their_same hash k _ ρs fA fB hr edits tagEdits, key_same ρs fA fB hr,
          Defer.upd_idem, Defer.upd_idem]
      · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr absent s mm air lost g st hist
          pool fl
    · rw [rearr, ite_eq_right hj]
      simp only [veilT]
      split
      · rw [Defer.upd_other fl i j _ hj, Defer.upd_other fl i j _ hj]
        refine Late.feed_same _ _ _ _ _ (fun f => ?_) rfl
        rw [Defer.upd_comm fl i j (some fA) none (fun hh => hj hh.symm),
          Defer.upd_comm fl i j (some fB) none (fun hh => hj hh.symm)]
        exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr _ _ _ _ _ _ _ hist _ _
      · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr absent s mm air lost g st hist
          pool fl
  | _, _, _, .early j z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    split
    · by_cases hj : j = i
      · rw [hj, Defer.upd_same, Defer.upd_same]
        simp only [feed]
        rw [key_same ρs fA fB hr]
        split
        · exact hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next s mm air (i :: lost) g st
            hist pool fl
      · rw [Defer.upd_other fl i j _ hj, Defer.upd_other fl i j _ hj]
        refine Late.feed_same _ _ _ _ _ (fun f => ?_)
          (veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next s mm air (j :: lost) g st hist
            pool fl)
        split
        · exact hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _
        · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next s mm air (j :: lost) g st
            hist pool fl
    · exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next s mm air lost g st hist pool fl
  | _, _, _, .confirm j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    exact Late.feed_same _ _ _ _ _
      (fun ok => veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr _ _ mm air lost _ st hist pool
        fl)
      (veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr (next false) s mm air lost g st hist pool
        fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    exact veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next _ mm air lost g st hist pool fl
  | _, _, _, .solo j key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [rearr, veilT]
    exact Late.solo_same _ _ _ _ _ _ _ _ _
      (hF _ _ _ _ k s mm air lost g st hist _ _ pool _ _)
      (fun rest => veilT_rearr hash h txt Lf Cf hF k i ρs fA fB hr next _ mm air lost g st hist
        rest fl)

end Sym

/-! ## Strategies that choose routes by what was read -/

section Marks

variable {L w : Nat}

/-- The marks of the routes read by the rule, at their actual places. -/
def marks : (n : Nat) → (Seen L w → Nat) → {j : Nat} → Tape (BitVec L) j → Tape (BitVec w) j →
    Tape Bool j
  | 0, _, j, _, _ => noTaps j
  | _+1, _, 0, .nil, .nil => .nil
  | n+1, rule, _+1, P, τ =>
    insertAt (rule []) true
      (marks n (fun vs => rule (((extract (rule []) P).1, (extract (rule []) τ).1) :: vs))
        (extract (rule []) P).2 (extract (rule []) τ).2)

/-- The marks of the first `n` routes out of `j`. -/
def firstN : (n : Nat) → (j : Nat) → Tape Bool j
  | _, 0 => .nil
  | 0, j+1 => .cons false (firstN 0 j)
  | n+1, j+1 => .cons true (firstN n j)

/-- What was read on the first `n` routes, reconstructed from the observation. -/
def seenO : (n : Nat) → {j : Nat} → Tape (Option (BitVec L)) j → Tape (Option (BitVec w)) j →
    Seen L w
  | 0, _, _, _ => []
  | _+1, 0, .nil, .nil => []
  | n+1, _+1, .cons (some p) o1, .cons (some t) o2 => (p, t) :: seenO n o1 o2
  | _+1, _+1, .cons none _, .cons _ _ => []
  | _+1, _+1, .cons (some _) _, .cons none _ => []

theorem tapped_insert : ∀ {j : Nat} (ρ : Nat) (b : Bool) (t : Tape Bool j),
    tapped (insertAt ρ b t) = (if b then 1 else 0) + tapped t
  | 0, ρ, b, .nil => by
    rw [insert_nil]
    rfl
  | _+1, 0, _, _ => rfl
  | _+1, ρ+1, b, .cons y rest => by
    show (if y then 1 else 0) + tapped (insertAt ρ b rest) =
      (if b then 1 else 0) + ((if y then 1 else 0) + tapped rest)
    rw [tapped_insert ρ b rest]
    omega

/-- A rule with `n` readings marks at most `n` routes. -/
theorem tapped_marks : ∀ (n : Nat) (rule : Seen L w → Nat) {j : Nat} (P : Tape (BitVec L) j)
    (τ : Tape (BitVec w) j), tapped (marks n rule P τ) ≤ n
  | 0, _, j, _, _ => by
    show tapped (noTaps j) ≤ 0
    rw [tapped_noTaps]
    exact Nat.le_refl 0
  | _+1, _, 0, .nil, .nil => Nat.zero_le _
  | n+1, rule, _+1, P, τ => by
    rw [marks, tapped_insert]
    have ih := tapped_marks n
      (fun vs => rule (((extract (rule []) P).1, (extract (rule []) τ).1) :: vs))
      (extract (rule []) P).2 (extract (rule []) τ).2
    show 1 + _ ≤ n + 1
    omega

theorem tapped_firstN : ∀ (n j : Nat), tapped (firstN n j) ≤ n
  | _, 0 => Nat.zero_le _
  | 0, j+1 => by
    have ih := tapped_firstN 0 j
    show 0 + tapped (firstN 0 j) ≤ 0
    omega
  | n+1, j+1 => by
    have ih := tapped_firstN n j
    show 1 + tapped (firstN n j) ≤ n + 1
    omega

/-- The observation of the first `n` routes is the reading of the first `n` routes in a row. -/
theorem seen_observe : ∀ (n : Nat) {j : Nat} (P : Tape (BitVec L) j) (τ : Tape (BitVec w) j),
    seenO n (observe (firstN n j) P) (observe (firstN n j) τ) = front n P τ
  | 0, _, _, _ => rfl
  | _+1, 0, .nil, .nil => rfl
  | n+1, j+1, .cons p ps, .cons t ts => by
    show (p, t) :: seenO n (observe (firstN n j) ps) (observe (firstN n j) ts) =
      (p, t) :: front n ps ts
    rw [seen_observe n ps ts]

end Marks

section Plan

variable {K : Type} {d v w c m : Nat}

/-- The strategy of an adversary that chooses the routes of an attempt to read by what has
already been read. The steps are those of `Veil.VPlan`, except sending. The step
`start i n rule next refused` sends an attempt under the mask `i`: the adversary reads `n`
routes one at a time; which one to read next is told by the rule `rule` from what has already
been read, namely the key packets and tag shares on the routes read (`reads`). The continuation
`next` receives what was read in reading order. All readings happen at the sending: this strategy
cannot read one more route later, by what happened in the game after the sending. The rule names
a route among the unread ones: there is no repeated reading. The number of readings `n` is the
same whatever is read; if it exceeds the number of routes, all are read. -/
inductive XPlan (d v w c m : Nat) : Nat → Nat → Nat → Type where
  | done {e r q : Nat} : XPlan d v w c m e r q
  | send {e r q : Nat} (n : Nat) (j : Nat) (next : Packet d v → XPlan d v w c m e r q) :
      XPlan d v w c m e r q
  | deliver {e r q : Nat} (n : Nat) (packet : Packet d v)
      (next : Bool → XPlan d v w c m e r q) : XPlan d v w c m e r q
  | start {e r q : Nat} (i : Nat) (n : Nat)
      (rule : Seen (((d + v) + c) + (w + w)) w → Nat)
      (next : Seen (((d + v) + c) + (w + w)) w → XPlan d v w c m e r q)
      (refused : XPlan d v w c m (e+1) r q) : XPlan d v w c m (e+1) r q
  | land {e r q : Nat} (i : Nat) (edits : Tape (Edit (((d + v) + c) + (w + w))) (m+1))
      (tagEdits : Tape (Edit w) (m+1))
      (echo : Bool → Option (BitVec c) → Option (BitVec c))
      (next : Bool → Option (BitVec c) → XPlan d v w c m e r q)
      (absent : XPlan d v w c m e (r+1) q) : XPlan d v w c m e (r+1) q
  | early {e r q : Nat} (i : Nat) (z : BitVec c) (next : XPlan d v w c m e r q) :
      XPlan d v w c m e r (q+1)
  | confirm {e r q : Nat} (i : Nat) (next : Bool → XPlan d v w c m e r q) :
      XPlan d v w c m e r q
  | restartA {e r q : Nat} (next : XPlan d v w c m e r q) : XPlan d v w c m e r q
  | restartB {e r q : Nat} (next : XPlan d v w c m e r q) : XPlan d v w c m e r q
  | solo {e r q : Nat} (i : Nat) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
      (next : XPlan d v w c m e r q) : XPlan d v w c m e (r+1) q

/-- In every sending the adversary reads at most `m` routes out of `m + 1`. -/
def XPlan.Incomplete : {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, (next p).Incomplete
  | _, _, _, .deliver _ _ next => ∀ ok, (next ok).Incomplete
  | _, _, _, .start _ n _ next refused =>
    n ≤ m ∧ (∀ vals, (next vals).Incomplete) ∧ refused.Incomplete
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, (next acc rp).Incomplete) ∧ absent.Incomplete
  | _, _, _, .early _ _ next => next.Incomplete
  | _, _, _, .confirm _ next => ∀ b, (next b).Incomplete
  | _, _, _, .restartA next => next.Incomplete
  | _, _, _, .restartB next => next.Incomplete
  | _, _, _, .solo _ _ _ next => next.Incomplete

/-- The translation into an ordinary strategy. The sending step reads the first `n` routes in a
row; the rest of the strategy receives what was read as if it had been read by the rule, and the
edits of the attempt are permuted: the edit named for the route that the rule would read `t`-th
stands at place `t` (`rearr`). The other steps translate to themselves. The bounds `e`, `r`, `q`
are the same: they are part of the result type. -/
def tr : {e r q : Nat} → XPlan d v w c m e r q → VPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next => .send n j (fun p => tr (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => tr (next ok))
  | _, _, _, .start i n rule next refused =>
    .start i (firstN n (m+1))
      (fun o1 o2 => rearr (path n rule (seenO n o1 o2)) i (tr (next (seenO n o1 o2))))
      (tr refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo (fun acc rp => tr (next acc rp)) (tr absent)
  | _, _, _, .early i z next => .early i z (tr next)
  | _, _, _, .confirm i next => .confirm i (fun b => tr (next b))
  | _, _, _, .restartA next => .restartA (tr next)
  | _, _, _, .restartB next => .restartB (tr next)
  | _, _, _, .solo i key tg next => .solo i key tg (tr next)

/-- The game of a strategy that chooses routes by what was read. The steps are those of
`Adaptive.veilT`; two places differ. At the sending step the rest of the strategy receives what
was read by the rule (`reads`), while the table of attempts in flight records the marks of the
routes actually read (`marks`). At the stop point the continuation `Cf` receives the rest of
the strategy in its translation `tr`; in the theorems it reads neither the rest of the strategy
nor the attempts in flight (`Flat`). -/
def veilQ {K : Type} (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v)
    (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    {e r q : Nat} → Sys → Memo → List Nat → List Nat → Watch → State d v w c m →
      List (BitVec d) → XPlan d v w c m e r q → List (MCell w) →
      VFlights (((d + v) + c) + (w + w)) w m → Nat
  | e, _, _, s, _, air, lost, g, st, hist, .done, _, _ =>
    Lf e s air lost g st hist
  | _, _, _, s, mm, air, lost, g, st, hist, .send n j next, pool, fl =>
    feed (txt j s st)
      (fun x =>
        if !holdsA s n && aliceSends toBob s n then
          veilQ hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl
        else
          veilQ hash h txt Lf Cf k s mm air lost g (stepSend h n x st).2 hist
            (next (stepSend h n x st).1) pool fl)
      (veilQ hash h txt Lf Cf k s mm air lost g st hist (next (0, 0)) pool fl)
  | _, _, _, s, mm, air, lost, g, st, hist, .deliver n p next, pool, fl =>
    veilQ hash h txt Lf Cf k s mm air lost g (stepCheck h n p st).2
      (note hist (opened h n p st)) (next (stepCheck h n p st).1) pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .start i n rule next refused, pool, fl =>
    if mayStart s air i then
      feed (look (none, none) i pool).1
        (fun a => mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) fun P =>
          mass (tapes (words w) m) fun sm =>
            veilQ hash h txt Lf Cf k s mm (i :: air) lost g st hist
              (next (reads n rule P (split (tag (hash k) a (combine P)) sm)))
              (Resume.upd (fun cl : MCell w => (takeA cl).2) i pool)
              (Defer.upd fl i (some ⟨a, marks n rule P (split (tag (hash k) a (combine P)) sm), P,
                split (tag (hash k) a (combine P)) sm⟩)))
        0
    else veilQ hash h txt Lf Cf k s mm air lost g st hist refused pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .land i edits tagEdits echo next absent, pool, fl =>
    if inAir s air i then
      feed (fl i) (fun f =>
        veilQ hash h txt Lf Cf k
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
          (Defer.upd fl i none)) 0
    else veilQ hash h txt Lf Cf k s mm air lost g st hist absent pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .early i z next, pool, fl =>
    if awaits air lost i then
      feed (fl i)
        (fun f => if confTest (d := d) (v := v) z (outOf (combine f.packets)) then
            Cf e (.early i z) k s mm air lost g st hist (tr next) pool fl
          else veilQ hash h txt Lf Cf k s mm air (i :: lost) g st hist next pool fl)
        (veilQ hash h txt Lf Cf k s mm air (i :: lost) g st hist next pool fl)
    else veilQ hash h txt Lf Cf k s mm air lost g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .confirm i next, pool, fl =>
    feed (memoFind i mm)
      (fun ok => veilQ hash h txt Lf Cf k (step s (.confirm i ok)) mm air lost
        (g.answered toBob s i ok st.cells) st hist (next (gives s i ok)) pool fl)
      (veilQ hash h txt Lf Cf k s mm air lost g st hist (next false) pool fl)
  | _, _, _, s, mm, air, _, g, st, hist, .restartA next, pool, fl =>
    veilQ hash h txt Lf Cf k (step s .restartA) mm air air g st hist next pool fl
  | _, _, _, s, mm, air, lost, g, st, hist, .restartB next, pool, fl =>
    veilQ hash h txt Lf Cf k (step s .restartB) mm air lost g st hist next pool fl
  | e, _, _, s, mm, air, lost, g, st, hist, .solo i key tg next, pool, fl =>
    trySolo (Cf e (.solo i key tg) k s mm air lost g st hist (tr next) pool fl)
      (fun rest =>
        veilQ hash h txt Lf Cf k (step s (.stray i)) mm air lost g st hist next rest fl)
      (hash k) key tg (look (none, none) i pool).2
      (Resume.upd (fun cl : MCell w => (takeSolo cl).2) i pool)

/-- The sending step. The sum over the randomness of the attempt of the count of the game in
which the routes are read by the rule equals the sum of the count of the game in which the first
`n` routes are read and the edits in the rest of the strategy are permuted. The rest of the
strategy `K'` is any ordinary strategy of what was read; the state, the stock and the other
attempts in flight are arbitrary. Condition: the continuation after a stop reads neither the
rest of the strategy nor the attempts in flight (`Flat`). -/
theorem start_probe (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (hF : Flat Cf) (k : K) (i n : Nat)
    (rule : Seen (((d + v) + c) + (w + w)) w → Nat) {e r q : Nat}
    (K' : Seen (((d + v) + c) + (w + w)) w → VPlan d v w c m e r q) (a : BitVec w)
    (s : Sys) (mm : Memo) (air lost : List Nat) (g : Watch) (st : State d v w c m)
    (hist : List (BitVec d)) (pool : List (MCell w))
    (fl : VFlights (((d + v) + c) + (w + w)) w m) :
    mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          veilT hash h txt Lf Cf k s mm air lost g st hist
            (K' (reads n rule P (split (tag (hash k) a (combine P)) sm))) pool
            (Defer.upd fl i (some ⟨a, marks n rule P (split (tag (hash k) a (combine P)) sm), P,
              split (tag (hash k) a (combine P)) sm⟩)))) =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm =>
          veilT hash h txt Lf Cf k s mm air lost g st hist
            (rearr (path n rule (seenO n (observe (firstN n (m+1)) P)
                (observe (firstN n (m+1)) (split (tag (hash k) a (combine P)) sm)))) i
              (K' (seenO n (observe (firstN n (m+1)) P)
                (observe (firstN n (m+1)) (split (tag (hash k) a (combine P)) sm))))) pool
            (Defer.upd fl i (some ⟨a, firstN n (m+1), P,
              split (tag (hash k) a (combine P)) sm⟩)))) := by
  have conv : ∀ F : Tape (BitVec (((d + v) + c) + (w + w))) (m+1) → Tape (BitVec w) (m+1) → Nat,
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) m) (fun sm => F P (split (tag (hash k) a (combine P)) sm))) =
      mass (tapes (words (((d + v) + c) + (w + w))) (m+1)) (fun P =>
        mass (tapes (words w) (m+1)) (fun τ =>
          if combine τ = tag (hash k) a (combine P) then F P τ else 0)) :=
    fun F => mass_congr _ (fun P =>
      Veil.mass_split_tape (tag (hash k) a (combine P)) (fun τ => F P τ))
  refine (conv (fun P τ => veilT hash h txt Lf Cf k s mm air lost g st hist
    (K' (reads n rule P τ)) pool
    (Defer.upd fl i (some ⟨a, marks n rule P τ, P, τ⟩)))).trans ?_
  refine Eq.trans ?_ (conv (fun P τ => veilT hash h txt Lf Cf k s mm air lost g st hist
    (rearr (path n rule (seenO n (observe (firstN n (m+1)) P) (observe (firstN n (m+1)) τ))) i
      (K' (seenO n (observe (firstN n (m+1)) P) (observe (firstN n (m+1)) τ)))) pool
    (Defer.upd fl i (some ⟨a, firstN n (m+1), P, τ⟩)))).symm
  refine (reads_front n rule (fun κ => tag (hash k) a κ)
    (fun vals V τV => veilT hash h txt Lf Cf k s mm air lost g st hist (K' vals) pool
      (Defer.upd fl i (some ⟨a, marks n rule V τV, V, τV⟩)))).trans ?_
  apply mass_congr
  intro P
  apply mass_congr
  intro τ
  rw [seen_observe]
  split
  · exact veilT_rearr hash h txt Lf Cf hF k i (path n rule (front n P τ))
      ⟨a, marks n rule (unarr (path n rule (front n P τ)) P)
        (unarr (path n rule (front n P τ)) τ), unarr (path n rule (front n P τ)) P,
        unarr (path n rule (front n P τ)) τ⟩
      ⟨a, firstN n (m+1), P, τ⟩ ⟨rfl, rfl⟩ (K' (front n P τ)) s mm air lost g st hist pool fl
  · rfl

/-- The main equality. The count of the game of a strategy that chooses the routes to read by
what has already been read equals the count of the game `Adaptive.veilT` of the ordinary strategy
`tr A`, which reads the first routes in a row. This holds for every hash key, every stock of
masks, any state and attempts in flight, any block-picking rule, any leaf payoff and any
continuation after a stop that reads neither the rest of the strategy nor the attempts in flight
(`Flat`). -/
theorem probe_exact (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (hF : Flat Cf) (k : K) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilQ hash h txt Lf Cf k s mm air lost g st hist A pool fl =
        veilT hash h txt Lf Cf k s mm air lost g st hist (tr A) pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    refine Late.feed_same _ _ _ _ _ (fun x => ?_)
      (probe_exact hash h txt Lf Cf hF k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact probe_exact hash h txt Lf Cf hF k (next (0, 0)) s mm air lost g st hist pool fl
    · exact probe_exact hash h txt Lf Cf hF k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    exact probe_exact hash h txt Lf Cf hF k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i n rule next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    split
    · refine Late.feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine Eq.trans (mass_congr _ (fun P => mass_congr _ (fun sm =>
        probe_exact hash h txt Lf Cf hF k _ s mm (i :: air) lost g st hist _ _))) ?_
      exact start_probe hash h txt Lf Cf hF k i n rule (fun vals => tr (next vals)) a s mm
        (i :: air) lost g st hist _ fl
    · exact probe_exact hash h txt Lf Cf hF k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilQ, tr, veilT]
    split
    · refine Late.feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact probe_exact hash h txt Lf Cf hF k _ _ _ _ _ _ _ hist _ _
    · exact probe_exact hash h txt Lf Cf hF k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    split
    · refine Late.feed_same _ _ _ _ _ (fun f => ?_)
        (probe_exact hash h txt Lf Cf hF k next s mm air (i :: lost) g st hist pool fl)
      split
      · rfl
      · exact probe_exact hash h txt Lf Cf hF k next s mm air (i :: lost) g st hist pool fl
    · exact probe_exact hash h txt Lf Cf hF k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    exact Late.feed_same _ _ _ _ _
      (fun ok => probe_exact hash h txt Lf Cf hF k _ _ mm air lost _ st hist pool fl)
      (probe_exact hash h txt Lf Cf hF k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    exact probe_exact hash h txt Lf Cf hF k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    exact probe_exact hash h txt Lf Cf hF k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilQ, tr, veilT]
    exact Late.solo_same _ _ _ _ _ _ _ _ _ rfl
      (fun rest => probe_exact hash h txt Lf Cf hF k next _ mm air lost g st hist rest fl)

end Plan

/-! ## Conditions on the strategy and the annotation under translation -/

section Kit

variable {K : Type} {d v w c m : Nat}

theorem flat_allCont :
    Flat (allCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem flat_noCont :
    Flat (noCont (K := K) (d := d) (v := v) (w := w) (c := c) (m := m)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem flat_stopX (M : Nat)
    (W : Sys → List Nat → List Nat → Watch → State d v w c m → List (BitVec d) → Bool) :
    Flat (stopX (K := K) M W) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem flat_sumCont {X : Type} (xs : List X) (C : X → Cont K d v w c m)
    (hC : ∀ x, Flat (C x)) : Flat (sumCont xs C) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl fl' =>
    mass_congr xs (fun x => hC x e r q stop k s mm air lost g st hist Q Q' pool fl fl')

theorem flat_afterMark (Cf : Cont K d v w c m) (hF : Flat Cf) : Flat (afterMark Cf) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl fl' =>
    hF e r q stop k s mm air lost g st hist (thenMark Q) (thenMark Q') pool fl fl'

theorem flat_after (n j : Nat) (Cf : Cont K d v w c m) (hF : Flat Cf) : Flat (after n j Cf) :=
  fun e r q stop k s mm air lost g st hist Q Q' pool fl fl' =>
    hF e r q stop k s mm air lost g st hist (thenSend n j Q) (thenSend n j Q') pool fl fl'

theorem flat_afters (Cf : Cont K d v w c m) (hF : Flat Cf) :
    ∀ (ns : List Nat) (j : Nat), Flat (afters ns j Cf)
  | [], _ => hF
  | n :: ns, j => flat_after n j _ (flat_afters Cf hF ns (j + 1))

/-- Permuting the edits does not change how many routes the strategy reads in each sending. -/
theorem rearr_incomplete (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q), Q.Incomplete → (rearr ρs i Q).Incomplete
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => rearr_incomplete ρs i (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => rearr_incomplete ρs i (next ok) (h ok)
  | _, _, _, .start j taps next refused, h => by
    rw [rearr]
    split
    · exact ⟨h.1, h.2.1, rearr_incomplete ρs i refused h.2.2⟩
    · exact ⟨h.1, fun ko to => rearr_incomplete ρs i (next ko to) (h.2.1 ko to),
        rearr_incomplete ρs i refused h.2.2⟩
  | _, _, _, .land j _ _ _ next absent, h => by
    rw [rearr]
    split
    · exact ⟨h.1, rearr_incomplete ρs i absent h.2⟩
    · exact ⟨fun acc rp => rearr_incomplete ρs i (next acc rp) (h.1 acc rp),
        rearr_incomplete ρs i absent h.2⟩
  | _, _, _, .early _ _ next, h => rearr_incomplete ρs i next h
  | _, _, _, .confirm _ next, h => fun b => rearr_incomplete ρs i (next b) (h b)
  | _, _, _, .restartA next, h => rearr_incomplete ρs i next h
  | _, _, _, .restartB next, h => rearr_incomplete ρs i next h
  | _, _, _, .solo _ _ _ next, h => rearr_incomplete ρs i next h

/-- If a strategy that chooses routes reads at most `m` routes in every sending, then its
translation also reads at most `m`. -/
theorem tr_incomplete : ∀ {e r q : Nat} (A : XPlan d v w c m e r q), A.Incomplete →
    (tr A).Incomplete
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => tr_incomplete (next p) (h p)
  | _, _, _, .deliver _ _ next, h => fun ok => tr_incomplete (next ok) (h ok)
  | _, _, _, .start i n _ next refused, h =>
    ⟨Nat.le_trans (tapped_firstN n (m+1)) h.1,
      fun o1 o2 => rearr_incomplete _ i _ (tr_incomplete (next (seenO n o1 o2)) (h.2.1 _)),
      tr_incomplete refused h.2.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => tr_incomplete (next acc rp) (h.1 acc rp), tr_incomplete absent h.2⟩
  | _, _, _, .early _ _ next, h => tr_incomplete next h
  | _, _, _, .confirm _ next, h => fun b => tr_incomplete (next b) (h b)
  | _, _, _, .restartA next, h => tr_incomplete next h
  | _, _, _, .restartB next, h => tr_incomplete next h
  | _, _, _, .solo _ _ _ next, h => tr_incomplete next h

/-- The strategy brings the receiver no packets under the reserved numbers `N` and `N + 1`: the
condition `Rule.Reserved` for strategies that choose routes. -/
def XPlan.Reserved (N : Nat) : {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ _ next => ∀ p, XPlan.Reserved N (next p)
  | _, _, _, .deliver n _ next => (n ≠ N ∧ n ≠ N + 1) ∧ ∀ ok, XPlan.Reserved N (next ok)
  | _, _, _, .start _ _ _ next refused =>
    (∀ vals, XPlan.Reserved N (next vals)) ∧ XPlan.Reserved N refused
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, XPlan.Reserved N (next acc rp)) ∧ XPlan.Reserved N absent
  | _, _, _, .early _ _ next => XPlan.Reserved N next
  | _, _, _, .confirm _ next => ∀ b, XPlan.Reserved N (next b)
  | _, _, _, .restartA next => XPlan.Reserved N next
  | _, _, _, .restartB next => XPlan.Reserved N next
  | _, _, _, .solo _ _ _ next => XPlan.Reserved N next

/-- The strategy asks in no step to seal block number `j`: the condition `Supply.Skips`. -/
def XPlan.Skips (j : Nat) : {e r q : Nat} → XPlan d v w c m e r q → Prop
  | _, _, _, .done => True
  | _, _, _, .send _ j' next => j' ≠ j ∧ ∀ p, XPlan.Skips j (next p)
  | _, _, _, .deliver _ _ next => ∀ ok, XPlan.Skips j (next ok)
  | _, _, _, .start _ _ _ next refused =>
    (∀ vals, XPlan.Skips j (next vals)) ∧ XPlan.Skips j refused
  | _, _, _, .land _ _ _ _ next absent =>
    (∀ acc rp, XPlan.Skips j (next acc rp)) ∧ XPlan.Skips j absent
  | _, _, _, .early _ _ next => XPlan.Skips j next
  | _, _, _, .confirm _ next => ∀ b, XPlan.Skips j (next b)
  | _, _, _, .restartA next => XPlan.Skips j next
  | _, _, _, .restartB next => XPlan.Skips j next
  | _, _, _, .solo _ _ _ next => XPlan.Skips j next

/-- The strategy requests no block with a number from `j` onward. -/
def XPlan.SkipsFrom (j : Nat) {e r q : Nat} (A : XPlan d v w c m e r q) : Prop :=
  ∀ i, j ≤ i → XPlan.Skips i A

theorem reserved_rearr (N : Nat) (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q), Reserved N Q → Reserved N (rearr ρs i Q)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => reserved_rearr N ρs i (next p) (h p)
  | _, _, _, .deliver _ _ next, h => ⟨h.1, fun ok => reserved_rearr N ρs i (next ok) (h.2 ok)⟩
  | _, _, _, .start j taps next refused, h => by
    rw [rearr]
    split
    · exact ⟨h.1, reserved_rearr N ρs i refused h.2⟩
    · exact ⟨fun ko to => reserved_rearr N ρs i (next ko to) (h.1 ko to),
        reserved_rearr N ρs i refused h.2⟩
  | _, _, _, .land j _ _ _ next absent, h => by
    rw [rearr]
    split
    · exact ⟨h.1, reserved_rearr N ρs i absent h.2⟩
    · exact ⟨fun acc rp => reserved_rearr N ρs i (next acc rp) (h.1 acc rp),
        reserved_rearr N ρs i absent h.2⟩
  | _, _, _, .early _ _ next, h => reserved_rearr N ρs i next h
  | _, _, _, .confirm _ next, h => fun b => reserved_rearr N ρs i (next b) (h b)
  | _, _, _, .restartA next, h => reserved_rearr N ρs i next h
  | _, _, _, .restartB next, h => reserved_rearr N ρs i next h
  | _, _, _, .solo _ _ _ next, h => reserved_rearr N ρs i next h

theorem reserved_tr (N : Nat) : ∀ {e r q : Nat} (A : XPlan d v w c m e r q),
    A.Reserved N → Reserved N (tr A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => fun p => reserved_tr N (next p) (h p)
  | _, _, _, .deliver _ _ next, h => ⟨h.1, fun ok => reserved_tr N (next ok) (h.2 ok)⟩
  | _, _, _, .start i n _ next refused, h =>
    ⟨fun o1 o2 => reserved_rearr N _ i _ (reserved_tr N (next (seenO n o1 o2)) (h.1 _)),
      reserved_tr N refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => reserved_tr N (next acc rp) (h.1 acc rp), reserved_tr N absent h.2⟩
  | _, _, _, .early _ _ next, h => reserved_tr N next h
  | _, _, _, .confirm _ next, h => fun b => reserved_tr N (next b) (h b)
  | _, _, _, .restartA next, h => reserved_tr N next h
  | _, _, _, .restartB next, h => reserved_tr N next h
  | _, _, _, .solo _ _ _ next, h => reserved_tr N next h

theorem skips_rearr (x : Nat) (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q), Skips x Q → Skips x (rearr ρs i Q)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => skips_rearr x ρs i (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => skips_rearr x ρs i (next ok) (h ok)
  | _, _, _, .start j taps next refused, h => by
    rw [rearr]
    split
    · exact ⟨h.1, skips_rearr x ρs i refused h.2⟩
    · exact ⟨fun ko to => skips_rearr x ρs i (next ko to) (h.1 ko to),
        skips_rearr x ρs i refused h.2⟩
  | _, _, _, .land j _ _ _ next absent, h => by
    rw [rearr]
    split
    · exact ⟨h.1, skips_rearr x ρs i absent h.2⟩
    · exact ⟨fun acc rp => skips_rearr x ρs i (next acc rp) (h.1 acc rp),
        skips_rearr x ρs i absent h.2⟩
  | _, _, _, .early _ _ next, h => skips_rearr x ρs i next h
  | _, _, _, .confirm _ next, h => fun b => skips_rearr x ρs i (next b) (h b)
  | _, _, _, .restartA next, h => skips_rearr x ρs i next h
  | _, _, _, .restartB next, h => skips_rearr x ρs i next h
  | _, _, _, .solo _ _ _ next, h => skips_rearr x ρs i next h

theorem skips_tr (x : Nat) : ∀ {e r q : Nat} (A : XPlan d v w c m e r q),
    A.Skips x → Skips x (tr A)
  | _, _, _, .done, _ => trivial
  | _, _, _, .send _ _ next, h => ⟨h.1, fun p => skips_tr x (next p) (h.2 p)⟩
  | _, _, _, .deliver _ _ next, h => fun ok => skips_tr x (next ok) (h ok)
  | _, _, _, .start i n _ next refused, h =>
    ⟨fun o1 o2 => skips_rearr x _ i _ (skips_tr x (next (seenO n o1 o2)) (h.1 _)),
      skips_tr x refused h.2⟩
  | _, _, _, .land _ _ _ _ next absent, h =>
    ⟨fun acc rp => skips_tr x (next acc rp) (h.1 acc rp), skips_tr x absent h.2⟩
  | _, _, _, .early _ _ next, h => skips_tr x next h
  | _, _, _, .confirm _ next, h => fun b => skips_tr x (next b) (h b)
  | _, _, _, .restartA next, h => skips_tr x next h
  | _, _, _, .restartB next, h => skips_tr x next h
  | _, _, _, .solo _ _ _ next, h => skips_tr x next h

theorem skipsFrom_tr (j : Nat) {e r q : Nat} (A : XPlan d v w c m e r q)
    (h : A.SkipsFrom j) : SkipsFrom j (tr A) :=
  fun x hx => skips_tr x A (h x hx)

end Kit

/-! ## Annotation of the strategy under translation -/

section Annotate

variable {d v w c m : Nat}

/-- The annotation `Transfer.annotate` for strategies that choose routes: the same `deliver`
steps with the places of the masks and the marks of the control blocks; the sending step of an
attempt does not change. -/
def annotateX (N : Nat) (tk : Nat → Bool) :
    {e r q : Nat} → XPlan d v w c m e r q → XPlan d v w c m e r q
  | _, _, _, .done => .done
  | _, _, _, .send n j next =>
    match tk j with
    | true =>
      .deliver (N+1) (slotWord n, 0) (fun _ => .send n j (fun p => annotateX N tk (next p)))
    | false => .send n j (fun p => annotateX N tk (next p))
  | _, _, _, .deliver n p next => .deliver n p (fun ok => annotateX N tk (next ok))
  | _, _, _, .start i n rule next refused =>
    .start i n rule (fun vals => annotateX N tk (next vals)) (annotateX N tk refused)
  | _, _, _, .land i edits tagEdits echo next absent =>
    .land i edits tagEdits echo
      (fun acc rp => .deliver N (slotWord i, 0) (fun _ => annotateX N tk (next acc rp)))
      (annotateX N tk absent)
  | _, _, _, .early i z next => .early i z (annotateX N tk next)
  | _, _, _, .confirm i next =>
    .confirm i (fun b =>
      match b with
      | true => .deliver N (slotWord i, 0) (fun _ => annotateX N tk (next true))
      | false => annotateX N tk (next false))
  | _, _, _, .restartA next => .restartA (annotateX N tk next)
  | _, _, _, .restartB next => .restartB (annotateX N tk next)
  | _, _, _, .solo i key tg next => .solo i key tg (annotateX N tk next)

/-- Annotation and permutation of the edits commute. -/
theorem annotate_rearr (N : Nat) (tk : Nat → Bool) (ρs : List Nat) (i : Nat) :
    ∀ {e r q : Nat} (Q : VPlan d v w c m e r q),
      annotate N tk (rearr ρs i Q) = rearr ρs i (annotate N tk Q)
  | _, _, _, .done => rfl
  | _, _, _, .send n j next => by
    have ih : (fun p => annotate N tk (rearr ρs i (next p))) =
        (fun p => rearr ρs i (annotate N tk (next p))) :=
      funext (fun p => annotate_rearr N tk ρs i (next p))
    rw [rearr, annotate, annotate]
    cases tk j with
    | true =>
      show VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => annotate N tk (rearr ρs i (next p)))) =
        rearr ρs i (VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => annotate N tk (next p))))
      rw [ih]
      rfl
    | false =>
      show VPlan.send n j (fun p => annotate N tk (rearr ρs i (next p))) =
        rearr ρs i (VPlan.send n j (fun p => annotate N tk (next p)))
      rw [ih]
      rfl
  | _, _, _, .deliver n p next => by
    have ih : (fun ok => annotate N tk (rearr ρs i (next ok))) =
        (fun ok => rearr ρs i (annotate N tk (next ok))) :=
      funext (fun ok => annotate_rearr N tk ρs i (next ok))
    show VPlan.deliver n p (fun ok => annotate N tk (rearr ρs i (next ok))) =
      VPlan.deliver n p (fun ok => rearr ρs i (annotate N tk (next ok)))
    rw [ih]
  | _, _, _, .start j taps next refused => by
    by_cases hj : j = i
    · have e1 : rearr ρs i (VPlan.start j taps next refused) =
          .start j taps next (rearr ρs i refused) := by
        rw [rearr, ite_eq_left hj]
      have e2 : rearr ρs i (VPlan.start j taps (fun ko to => annotate N tk (next ko to))
            (annotate N tk refused)) =
          .start j taps (fun ko to => annotate N tk (next ko to))
            (rearr ρs i (annotate N tk refused)) := by
        rw [rearr, ite_eq_left hj]
      rw [e1]
      show VPlan.start j taps (fun ko to => annotate N tk (next ko to))
          (annotate N tk (rearr ρs i refused)) =
        rearr ρs i (VPlan.start j taps (fun ko to => annotate N tk (next ko to))
          (annotate N tk refused))
      rw [e2, annotate_rearr N tk ρs i refused]
    · have e1 : rearr ρs i (VPlan.start j taps next refused) =
          .start j taps (fun ko to => rearr ρs i (next ko to)) (rearr ρs i refused) := by
        rw [rearr, ite_eq_right hj]
      have e2 : rearr ρs i (VPlan.start j taps (fun ko to => annotate N tk (next ko to))
            (annotate N tk refused)) =
          .start j taps (fun ko to => rearr ρs i (annotate N tk (next ko to)))
            (rearr ρs i (annotate N tk refused)) := by
        rw [rearr, ite_eq_right hj]
      have ih : (fun ko to => annotate N tk (rearr ρs i (next ko to))) =
          (fun ko to => rearr ρs i (annotate N tk (next ko to))) :=
        funext (fun ko => funext (fun to => annotate_rearr N tk ρs i (next ko to)))
      rw [e1]
      show VPlan.start j taps (fun ko to => annotate N tk (rearr ρs i (next ko to)))
          (annotate N tk (rearr ρs i refused)) =
        rearr ρs i (VPlan.start j taps (fun ko to => annotate N tk (next ko to))
          (annotate N tk refused))
      rw [e2, ih, annotate_rearr N tk ρs i refused]
  | _, _, _, .land j edits tagEdits echo next absent => by
    by_cases hj : j = i
    · have e1 : rearr ρs i (VPlan.land j edits tagEdits echo next absent) =
          .land j (arr ρs edits) (arr ρs tagEdits) echo next (rearr ρs i absent) := by
        rw [rearr, ite_eq_left hj]
      have e2 : rearr ρs i (VPlan.land j edits tagEdits echo
            (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
            (annotate N tk absent)) =
          .land j (arr ρs edits) (arr ρs tagEdits) echo
            (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
            (rearr ρs i (annotate N tk absent)) := by
        rw [rearr, ite_eq_left hj]
      rw [e1]
      show VPlan.land j (arr ρs edits) (arr ρs tagEdits) echo
          (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
          (annotate N tk (rearr ρs i absent)) =
        rearr ρs i (VPlan.land j edits tagEdits echo
          (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
          (annotate N tk absent))
      rw [e2, annotate_rearr N tk ρs i absent]
    · have e1 : rearr ρs i (VPlan.land j edits tagEdits echo next absent) =
          .land j edits tagEdits echo (fun acc rp => rearr ρs i (next acc rp))
            (rearr ρs i absent) := by
        rw [rearr, ite_eq_right hj]
      have e2 : rearr ρs i (VPlan.land j edits tagEdits echo
            (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
            (annotate N tk absent)) =
          .land j edits tagEdits echo
            (fun acc rp => .deliver N (slotWord j, 0)
              (fun _ => rearr ρs i (annotate N tk (next acc rp))))
            (rearr ρs i (annotate N tk absent)) := by
        rw [rearr, ite_eq_right hj]
        rfl
      have ih : (fun (acc : Bool) (rp : Option (BitVec c)) =>
            VPlan.deliver N (slotWord j, 0)
              (fun _ => annotate N tk (rearr ρs i (next acc rp)))) =
          (fun acc rp => VPlan.deliver N (slotWord j, 0)
              (fun _ => rearr ρs i (annotate N tk (next acc rp)))) :=
        funext (fun acc => funext (fun rp => by
          rw [annotate_rearr N tk ρs i (next acc rp)]))
      rw [e1]
      show VPlan.land j edits tagEdits echo
          (fun acc rp => .deliver N (slotWord j, 0)
            (fun _ => annotate N tk (rearr ρs i (next acc rp))))
          (annotate N tk (rearr ρs i absent)) =
        rearr ρs i (VPlan.land j edits tagEdits echo
          (fun acc rp => .deliver N (slotWord j, 0) (fun _ => annotate N tk (next acc rp)))
          (annotate N tk absent))
      rw [e2, ih, annotate_rearr N tk ρs i absent]
  | _, _, _, .early j z next => by
    show VPlan.early j z (annotate N tk (rearr ρs i next)) =
      VPlan.early j z (rearr ρs i (annotate N tk next))
    rw [annotate_rearr N tk ρs i next]
  | _, _, _, .confirm j next => by
    rw [rearr, annotate, annotate, rearr]
    refine congrArg (VPlan.confirm j) (funext (fun b => ?_))
    cases b with
    | false => exact annotate_rearr N tk ρs i (next false)
    | true =>
      show VPlan.deliver N (slotWord j, 0) (fun _ => annotate N tk (rearr ρs i (next true))) =
        rearr ρs i (VPlan.deliver N (slotWord j, 0) (fun _ => annotate N tk (next true)))
      rw [annotate_rearr N tk ρs i (next true)]
      rfl
  | _, _, _, .restartA next => by
    show VPlan.restartA (annotate N tk (rearr ρs i next)) =
      VPlan.restartA (rearr ρs i (annotate N tk next))
    rw [annotate_rearr N tk ρs i next]
  | _, _, _, .restartB next => by
    show VPlan.restartB (annotate N tk (rearr ρs i next)) =
      VPlan.restartB (rearr ρs i (annotate N tk next))
    rw [annotate_rearr N tk ρs i next]
  | _, _, _, .solo j key tg next => by
    show VPlan.solo j key tg (annotate N tk (rearr ρs i next)) =
      VPlan.solo j key tg (rearr ρs i (annotate N tk next))
    rw [annotate_rearr N tk ρs i next]

/-- The translation of an annotated strategy is an annotated translation. -/
theorem tr_annotate (N : Nat) (tk : Nat → Bool) :
    ∀ {e r q : Nat} (A : XPlan d v w c m e r q),
      tr (annotateX N tk A) = annotate N tk (tr A)
  | _, _, _, .done => rfl
  | _, _, _, .send n j next => by
    have ih : (fun p => tr (annotateX N tk (next p))) = (fun p => annotate N tk (tr (next p))) :=
      funext (fun p => tr_annotate N tk (next p))
    rw [annotateX, tr, annotate]
    cases tk j with
    | true =>
      show VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => tr (annotateX N tk (next p)))) =
        VPlan.deliver (N+1) (slotWord n, 0)
          (fun _ => .send n j (fun p => annotate N tk (tr (next p))))
      rw [ih]
    | false =>
      show VPlan.send n j (fun p => tr (annotateX N tk (next p))) =
        VPlan.send n j (fun p => annotate N tk (tr (next p)))
      rw [ih]
  | _, _, _, .deliver n p next => by
    have ih : (fun ok => tr (annotateX N tk (next ok))) =
        (fun ok => annotate N tk (tr (next ok))) :=
      funext (fun ok => tr_annotate N tk (next ok))
    show VPlan.deliver n p (fun ok => tr (annotateX N tk (next ok))) =
      VPlan.deliver n p (fun ok => annotate N tk (tr (next ok)))
    rw [ih]
  | _, _, _, .start i n rule next refused => by
    have ih : (fun (o1 : Tape (Option (BitVec (((d + v) + c) + (w + w)))) (m+1))
          (o2 : Tape (Option (BitVec w)) (m+1)) =>
          rearr (path n rule (seenO n o1 o2)) i (tr (annotateX N tk (next (seenO n o1 o2))))) =
        (fun o1 o2 =>
          annotate N tk (rearr (path n rule (seenO n o1 o2)) i (tr (next (seenO n o1 o2))))) :=
      funext (fun o1 => funext (fun o2 => by
        rw [tr_annotate N tk (next (seenO n o1 o2)), annotate_rearr]))
    show VPlan.start i (firstN n (m+1))
        (fun o1 o2 => rearr (path n rule (seenO n o1 o2)) i
          (tr (annotateX N tk (next (seenO n o1 o2)))))
        (tr (annotateX N tk refused)) =
      VPlan.start i (firstN n (m+1))
        (fun o1 o2 => annotate N tk
          (rearr (path n rule (seenO n o1 o2)) i (tr (next (seenO n o1 o2)))))
        (annotate N tk (tr refused))
    rw [ih, tr_annotate N tk refused]
  | _, _, _, .land i edits tagEdits echo next absent => by
    have ih : (fun (acc : Bool) (rp : Option (BitVec c)) =>
          VPlan.deliver (d := d) (v := v) (w := w) (c := c) (m := m) N (slotWord i, 0)
            (fun _ => tr (annotateX N tk (next acc rp)))) =
        (fun acc rp => VPlan.deliver N (slotWord i, 0)
            (fun _ => annotate N tk (tr (next acc rp)))) :=
      funext (fun acc => funext (fun rp => by rw [tr_annotate N tk (next acc rp)]))
    show VPlan.land i edits tagEdits echo
        (fun acc rp => .deliver N (slotWord i, 0) (fun _ => tr (annotateX N tk (next acc rp))))
        (tr (annotateX N tk absent)) =
      VPlan.land i edits tagEdits echo
        (fun acc rp => .deliver N (slotWord i, 0) (fun _ => annotate N tk (tr (next acc rp))))
        (annotate N tk (tr absent))
    rw [ih, tr_annotate N tk absent]
  | _, _, _, .early i z next => by
    show VPlan.early i z (tr (annotateX N tk next)) = VPlan.early i z (annotate N tk (tr next))
    rw [tr_annotate N tk next]
  | _, _, _, .confirm i next => by
    rw [annotateX, tr, tr, annotate]
    refine congrArg (VPlan.confirm i) (funext (fun b => ?_))
    cases b with
    | false => exact tr_annotate N tk (next false)
    | true =>
      show VPlan.deliver N (slotWord i, 0) (fun _ => tr (annotateX N tk (next true))) =
        VPlan.deliver N (slotWord i, 0) (fun _ => annotate N tk (tr (next true)))
      rw [tr_annotate N tk (next true)]
  | _, _, _, .restartA next => by
    show VPlan.restartA (tr (annotateX N tk next)) = VPlan.restartA (annotate N tk (tr next))
    rw [tr_annotate N tk next]
  | _, _, _, .restartB next => by
    show VPlan.restartB (tr (annotateX N tk next)) = VPlan.restartB (annotate N tk (tr next))
    rw [tr_annotate N tk next]
  | _, _, _, .solo i key tg next => by
    show VPlan.solo i key tg (tr (annotateX N tk next)) =
      VPlan.solo i key tg (annotate N tk (tr next))
    rw [tr_annotate N tk next]

end Annotate

/-! ## The game from the start and the session estimates -/

section FromStart

variable {K : Type} {d v w c m : Nat}

/-- The game `Adaptive.veilT` with the block-picking rule "stream block" is the game
`Carry.veilG` on the same stream. -/
theorem veilT_stream (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (codes : List (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) :
    ∀ {e r q : Nat} (P : VPlan d v w c m e r q) (s : Sys) (mm : Memo) (air lost : List Nat)
      (g : Watch) (st : State d v w c m) (hist : List (BitVec d)) (pool : List (MCell w))
      (fl : VFlights (((d + v) + c) + (w + w)) w m),
      veilT hash h (Late.streamText codes) Lf Cf k s mm air lost g st hist P pool fl =
        veilG hash h codes Lf Cf k s mm air lost g st hist P pool fl
  | _, _, _, .done, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .send n j next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    refine Late.feed_same _ _ _ _ _ (fun x => ?_)
      (veilT_stream hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl)
    split
    · exact veilT_stream hash h codes Lf Cf k (next (0, 0)) s mm air lost g st hist pool fl
    · exact veilT_stream hash h codes Lf Cf k _ s mm air lost g _ hist pool fl
  | _, _, _, .deliver n p next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    exact veilT_stream hash h codes Lf Cf k _ s mm air lost g _ _ pool fl
  | _, _, _, .start i taps next refused, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    split
    · refine Late.feed_same _ _ _ _ _ (fun a => ?_) rfl
      refine mass_congr _ (fun P => ?_)
      refine mass_congr _ (fun sm => ?_)
      exact veilT_stream hash h codes Lf Cf k _ s mm (i :: air) lost g st hist _ _
    · exact veilT_stream hash h codes Lf Cf k refused s mm air lost g st hist pool fl
  | _, _, _, .land i edits tagEdits echo next absent, s, mm, air, lost, g, st, hist, pool,
      fl => by
    simp only [veilT, veilG]
    split
    · refine Late.feed_same _ _ _ _ _ (fun f => ?_) rfl
      exact veilT_stream hash h codes Lf Cf k _ _ _ _ _ _ _ hist _ _
    · exact veilT_stream hash h codes Lf Cf k absent s mm air lost g st hist pool fl
  | _, _, _, .early i z next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    split
    · refine Late.feed_same _ _ _ _ _ (fun f => ?_)
        (veilT_stream hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl)
      split
      · rfl
      · exact veilT_stream hash h codes Lf Cf k next s mm air (i :: lost) g st hist pool fl
    · exact veilT_stream hash h codes Lf Cf k next s mm air lost g st hist pool fl
  | _, _, _, .confirm i next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    exact Late.feed_same _ _ _ _ _
      (fun ok => veilT_stream hash h codes Lf Cf k _ _ mm air lost _ st hist pool fl)
      (veilT_stream hash h codes Lf Cf k (next false) s mm air lost g st hist pool fl)
  | _, _, _, .restartA next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    exact veilT_stream hash h codes Lf Cf k next _ mm air air g st hist pool fl
  | _, _, _, .restartB next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    exact veilT_stream hash h codes Lf Cf k next _ mm air lost g st hist pool fl
  | _, _, _, .solo i key tg next, s, mm, air, lost, g, st, hist, pool, fl => by
    simp only [veilT, veilG]
    exact Late.solo_same _ _ _ _ _ _ _ _ _ rfl
      (fun rest => veilT_stream hash h codes Lf Cf k next _ mm air lost g st hist rest fl)

/-- The game of a strategy that chooses routes by what was read, from the start: `p` shared
masks, no attempts in flight. -/
def probeGame (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (k : K) (p : Nat) {e r q : Nat}
    (A : XPlan d v w c m e r q) (pool : List (MCell w)) : Nat :=
  veilQ hash h txt Lf Cf k (init p) [] [] [] Watch.start State.start [] A pool (fun _ => none)

/-- The game from the start: the count of a strategy that chooses routes equals the count of the
game `Adaptive.veilT` of the ordinary strategy `tr A`. This is `probe_exact` for the initial
state. -/
theorem probe_game (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (txt : Nat → Sys → State d v w c m → Option (BitVec d))
    (Lf : LeafPay d v w c m) (Cf : Cont K d v w c m) (hF : Flat Cf) (k : K) (p : Nat)
    {e r q : Nat} (A : XPlan d v w c m e r q) (pool : List (MCell w)) :
    probeGame hash h txt Lf Cf k p A pool =
      veilT hash h txt Lf Cf k (init p) [] [] [] Watch.start State.start [] (tr A) pool
        (fun _ => none) :=
  probe_exact hash h txt Lf Cf hF k A (init p) [] [] [] Watch.start State.start [] pool
    (fun _ => none)

end FromStart

section Top

variable {s w m : Nat}

/-- The last session, bad outcome, for a strategy that chooses routes by what was read. The
game is the stopped game `ChainBad.badLast`; what is counted is the same as in
`ChainBad.last_bad`. The estimate is the same: `11r + 2q`, in units of `1 / 2^(w+1)`. Condition:
in every sending the strategy reads at most `m` routes out of `m + 1`. -/
theorem probe_last_bad (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete) :
    SecBound s w p
      (fun kd k pool => probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (Late.streamText codes) (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) k p A
        pool)
      ((veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (11 * r + 2 * q) := by
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
      probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes)
        (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) k p A pool) =
      badLast codes p (tr A) :=
    funext (fun kd => funext (fun k => funext (fun pool =>
      (probe_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes)
        (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) (flat_stopX 1 _) k p A
        pool).trans
      ((veilT_stream (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes
        (leafX 1 (onHist badSplit)) (stopX 1 (onHist badSplit)) k (tr A) (init p) [] [] []
        Watch.start State.start [] pool (fun _ => none)).trans
      ((veilG_stop (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes 1 (onHist badSplit) k
        (tr A) (init p) [] [] [] Watch.start State.start [] pool (fun _ => none)).trans
        (Nat.one_mul _))))))
  rw [e1]
  exact last_bad codes p (tr A) (tr_incomplete A inc)

/-- The last session, comparison of two worlds, for a strategy that chooses routes by what was
read. The game is `Carry.carryGame`. The estimate is the same as in `Rollover.carry_sec`:
`19r + 3q`. The conditions are those of `carry_sec`, and one more: the continuations after a stop
read neither the rest of the strategy nor the attempts in flight (`Flat`). -/
theorem probe_carry_sec (codes0 codes1 : List (BitVec (8 * (s+1))))
    (same : SameShape codes0 codes1) (p : Nat) {e r q : Nat}
    (A : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : A.Incomplete)
    (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
    (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd))
    (f0 : ∀ kd, Flat (C0 kd)) (f1 : ∀ kd, Flat (C1 kd)) :
    SecTilt s w p
      (fun kd k pool => probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (Late.streamText codes0) (leafX M (onHist (seenV T))) (C0 kd) k p A pool)
      (fun kd k pool => probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (Late.streamText codes1) (leafX M (onHist (seenV T))) (C1 kd) k p A pool)
      (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (19 * r + 3 * q) := by
  have e0 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
      probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes0)
        (leafX M (onHist (seenV T))) (C0 kd) k p A pool) =
      (fun kd k pool => veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0
        (leafX M (onHist (seenV T))) (C0 kd) k (init p) [] [] [] Watch.start State.start []
        (tr A) pool (fun _ => none)) :=
    funext (fun kd => funext (fun k => funext (fun pool =>
      (probe_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes0)
        (leafX M (onHist (seenV T))) (C0 kd) (f0 kd) k p A pool).trans
      (veilT_stream (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes0
        (leafX M (onHist (seenV T))) (C0 kd) k (tr A) (init p) [] [] [] Watch.start
        State.start [] pool (fun _ => none)))))
  have e1 : (fun (kd k : List Bool) (pool : List (MCell (w+1))) =>
      probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes1)
        (leafX M (onHist (seenV T))) (C1 kd) k p A pool) =
      (fun kd k pool => veilG (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1
        (leafX M (onHist (seenV T))) (C1 kd) k (init p) [] [] [] Watch.start State.start []
        (tr A) pool (fun _ => none)) :=
    funext (fun kd => funext (fun k => funext (fun pool =>
      (probe_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) (Late.streamText codes1)
        (leafX M (onHist (seenV T))) (C1 kd) (f1 kd) k p A pool).trans
      (veilT_stream (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd) codes1
        (leafX M (onHist (seenV T))) (C1 kd) k (tr A) (init p) [] [] [] Watch.start
        State.start [] pool (fun _ => none)))))
  rw [e0, e1]
  exact carry_sec codes0 codes1 same p (tr A) (tr_incomplete A inc) T M C0 C1 b0 b1

/-- The game "bad outcome" of a session with a rollover in which the device seals the ticket,
for a strategy that chooses routes by what was read: `Adaptive.badDevice` with the game `veilQ`
and the annotation `annotateX`. The payoffs are the same. -/
def badDeviceQ (codes : List (BitVec (8 * (s+1)))) (R t p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (T : List Nat → List Nat → BitVec (8 * (s+1)))
    (p2 rest : Nat) (F : Log s w m → List Bool → List Bool)
    (gs : Log s w m → List (List Bool)) (Γ : Log s w m → List Bool → FromSecret w) (N : Nat)
    {e r q : Nat} (A0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  fun kd k pool => probeGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
    (Adaptive.deviceText codes p T)
    (badLeaf (allLeaf N) (splitLeaf (allLeaf N)
      (rollLeaf ctl (List.range R) p t (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs
        (fun _ _ => N) (nextPay p2 (benchBits s w p2 rest) F Γ) (fun _ => 0))))
    (afterMark (afters (List.range R) (codes.length + 2^(8 * (s+1)))
      (sumCont (List.range N) (fun _ => allCont)))) k p (annotateX R tk A0) pool

/-- A bad outcome of a session with a rollover in which the device seals the ticket, and of
everything after it, for a strategy that chooses routes by what was read. The estimate is the
same as in `Adaptive.device_bad`: `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`. The
conditions are those of `device_bad`; the conditions on the strategy are written for a strategy
that chooses routes (`XPlan.Incomplete`, `XPlan.SkipsFrom`, `XPlan.Reserved`). -/
theorem probe_device_bad (codes : List (BitVec (8 * (s+1)))) (R t : Nat) (ht : t ≤ R) (p : Nat)
    (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk0 : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
    (t0 : BitVec (8 * (s+1))) (ht0 : ctl t0 = true)
    (T : List Nat → List Nat → BitVec (8 * (s+1))) (hT : ∀ l tr, ctl (T l tr) = true)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk0 j)
    (tkIn : ∀ j, tk0 j = true → j < codes.length)
    {e r q : Nat} (hr : r ≤ R) (A0 : XPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : A0.Incomplete) (sk : A0.SkipsFrom (codes.length + 2^(8 * (s+1))))
    (res : A0.Reserved R)
    (p2 rest κ : Nat) (fit : t * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (Γ : Log s w m → List Bool → FromSecret w) (N β : Nat)
    (hΓ : ∀ ℓ z, SecBound s w p2 (Γ ℓ z) N β) :
    SecBound s w p
      (badDeviceQ codes R t p (Adaptive.tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2 rest F
        gs Γ N A0)
      (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
      (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q)) := by
  have e1 : badDeviceQ codes R t p (Adaptive.tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2
      rest F gs Γ N A0 =
      Adaptive.badDevice codes R t p (Adaptive.tkExt codes.length (2^(8 * (s+1))) tk0) ctl T p2
        rest F gs Γ N (tr A0) :=
    funext (fun kd => funext (fun k => funext (fun pool => by
      refine (probe_game (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
        (Adaptive.deviceText codes p T) _ _
        (flat_afterMark _ (flat_afters _ (flat_sumCont _ _ (fun _ => flat_allCont)) _ _)) k p
        (annotateX R (Adaptive.tkExt codes.length (2^(8 * (s+1))) tk0) A0) pool).trans ?_
      rw [tr_annotate]
      rfl)))
  rw [e1]
  exact Adaptive.device_bad codes R t ht p hw tk0 ctl t0 ht0 T hT link tkIn hr (tr A0)
    (tr_incomplete A0 inc) (skipsFrom_tr _ A0 sk) (reserved_tr R A0 res) p2 rest κ fit F hF gs
    a γ len hγ Γ N β hΓ

end Top

/-! ## Checking the definitions on small parameters -/

section Small

/-- A rule of two readings on three routes: first the second route; if the packet read is zero,
then the first of the remaining ones, otherwise the second of the remaining ones. -/
def twoRule : Seen 2 1 → Nat
  | [] => 1
  | (x, _) :: _ => if x = 0 then 0 else 1

/-- The string that the adversary brings to Alice before delivery: the confirmation string of
the first packet read. -/
def guessOne : Seen (((0 + 0) + 1) + (1 + 1)) 1 → BitVec 1
  | [] => 0
  | (x, _) :: _ => confOf (d := 0) (v := 0) (outOf x)

/-- The confirmation string of the sum of the two packets read. -/
def guessTwo : Seen (((0 + 0) + 1) + (1 + 1)) 1 → BitVec 1
  | (x, _) :: (y, _) :: _ => confOf (d := 0) (v := 0) (outOf (x ^^^ y))
  | _ => 0

/-- A rule of two readings on three routes with one-bit packets: first the second route; if a
zero was read, then the first of the remaining ones, otherwise the second of the remaining
ones. -/
def bitRule : Seen (((0 + 0) + 1) + (0 + 0)) 0 → Nat
  | [] => 1
  | (x, _) :: _ => if x = 0 then 0 else 1

/-- The sum of the two one-bit packets read. -/
def guessBits : Seen (((0 + 0) + 1) + (0 + 0)) 0 → BitVec 1
  | (x, _) :: (y, _) :: _ => x ^^^ y
  | _ => 0

/-- Three routes, two are read; the second of them is chosen by the first packet read. The
early answer is composed from what was read. -/
def probeTwo : XPlan 0 0 0 1 2 1 0 1 :=
  .start 0 2 bitRule (fun vals => .early 0 (guessBits vals) .done) .done

/-- Two routes, one is read, the second; the early answer is composed from what was read. -/
def probeRun : XPlan 0 0 1 1 1 1 0 1 :=
  .start 0 1 (fun _ => 1) (fun vals => .early 0 (guessOne vals) .done) .done

/-- The same two routes, both read: the condition on the routes read is violated. -/
def probeSpy : XPlan 0 0 1 1 1 1 0 1 :=
  .start 0 2 (fun _ => 0) (fun vals => .early 0 (guessTwo vals) .done) .done

/-- The definitions are non-empty, and there is an example at the boundary of the condition on
the routes read.

* Reading by a rule on lists: for packets `1, 0, 2` the rule `twoRule` reads the second route,
  then the first, and marks them; for packets `1, 3, 2` it reads the second, then the third.
  The next route is chosen by what was read.
* The game: two routes, a confirmation string of one bit, a constant hash, 128 variants of
  sending. In the run `probeRun` one route is read, the second and not the first; the early
  answer composed from what was read matches in 64 variants out of 128, as by guessing. The
  ordinary strategy `tr probeRun` has the same count.
* In the run `probeSpy` both routes are read (the condition is violated): the early answer
  matches in all 128 variants.
* A game with a rule that depends on what was read: three routes, one-bit packets and string, no
  tag, 8 variants of sending. In the run `probeTwo` two routes are read, the second chosen by the
  first packet; the early answer composed from what was read matches in 4 variants out of 8. The
  ordinary strategy `tr probeTwo` has the same count. -/
theorem probe_counts :
    reads 2 twoRule (.cons (1 : BitVec 2) (.cons 0 (.cons 2 .nil)))
        (.cons (0 : BitVec 1) (.cons 1 (.cons 0 .nil))) = [(0, 1), (1, 0)] ∧
      marks 2 twoRule (.cons (1 : BitVec 2) (.cons 0 (.cons 2 .nil)))
        (.cons (0 : BitVec 1) (.cons 1 (.cons 0 .nil))) =
        .cons true (.cons true (.cons false .nil)) ∧
      reads 2 twoRule (.cons (1 : BitVec 2) (.cons 3 (.cons 2 .nil)))
        (.cons (0 : BitVec 1) (.cons 1 (.cons 0 .nil))) = [(3, 1), (2, 0)] ∧
      marks 2 twoRule (.cons (1 : BitVec 2) (.cons 3 (.cons 2 .nil)))
        (.cons (0 : BitVec 1) (.cons 1 (.cons 0 .nil))) =
        .cons false (.cons true (.cons true .nil)) ∧
      probeGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (Late.streamText []) noLeaf allCont () 1 probeRun [(some 0, some 0)] = 64 ∧
      veilT (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (Late.streamText []) noLeaf allCont () (init 1) [] [] [] Watch.start
        State.start [] (tr probeRun) [(some 0, some 0)] (fun _ => none) = 64 ∧
      probeGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
        (fun x => x) (Late.streamText []) noLeaf allCont () 1 probeSpy [(some 0, some 0)] =
        128 ∧
      veilSize (((0 + 0) + 1) + (1 + 1)) 1 1 = 128 ∧
      probeGame (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (Late.streamText []) noLeaf allCont () 1 probeTwo [(some 0, some 0)] = 4 ∧
      veilT (fun (_ : Unit) (_ : BitVec (((0 + 0) + 1) + (0 + 0))) => (0 : BitVec 0))
        (fun x => x) (Late.streamText []) noLeaf allCont () (init 1) [] [] [] Watch.start
        State.start [] (tr probeTwo) [(some 0, some 0)] (fun _ => none) = 4 ∧
      veilSize (((0 + 0) + 1) + (0 + 0)) 0 2 = 8 := by
  decide

end Small

end Routes
end Retry
