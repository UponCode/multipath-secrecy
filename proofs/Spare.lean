import Rollover

set_option autoImplicit false

/-!
# Keys of another cipher in a chain of sessions

For one session it is proved (`Supply.toeplitz_spare`) that the world in which a request for a
spare block hands the adversary the pad part of a piece, and the world in which the spare blocks
are uniform independent strings, differ by at most the bound of the session. For a chain of
sessions with rollovers there was only a lemma with a premise (`Rollover.sessions_spare`): "if
for every tuple of spare-block values the pair of chains satisfies the conditions
`Rollover.Sessions`". For streams with spare blocks this premise was not derived. Here it is
derived for valid tuples of values: in a session with a rollover the values are blocks that
are not tickets, and the chain conditions are extended by three more (see "Assumptions"). The
comparison with values on all blocks is also proved: to the bound is added an upper bound on the
fraction of tuples in which a ticket stands at the place of a spare block of a session with a
rollover.

## What key supply means in the model

Spare blocks are appended to the stream of a session. In the real world they are zero: a packet
under a zero block shows the strategy and the log the pad part of the piece that seals it
(`Carry.seal_zero`), which is everything the keys supplied to another cipher are cut from.
This happens if the sender has the piece, it is unused, and the ledger permits the sending;
which piece and when is decided by the strategy. The piece under which a spare block is sealed
is used, and the rule of the next session `Ticket.heldRule` does not name it. In the comparison
world, values stand at the places of the spare blocks, and the count is summed over tuples of
values: in `spare_two` over all of them, in `spare_chain` over a given list.

The strategy, the test, the rollover rule and the guesses about the receipt are the same in the
two worlds. The streams without spare blocks, the payoffs of leaves and the continuations may
differ. The statements read as key supply when they are the same in the two worlds.

## What is proved

* `SpareChain` - a chain of sessions to whose streams spare blocks are appended: each session
  has its own number. `spare_valid`: for every valid tuple of values the pair "real world,
  world with these values" is a chain `Rollover.Sessions` with the same number of variants and
  the same bound; the same holds for the pair in the reverse order. This is the premise of
  `Rollover.sessions_spare`.
* `spare_chain` - for any number of sessions: the fraction of "yes" in the real world and the
  mean fraction over the list of valid tuples differ by at most `β / 2^(w+1)` in both
  directions, where `β` is the bound of the chain: `19r + 3q` for the last session and
  `60r + 10q + γ` for each session with a rollover.
* `spare_two` - two sessions explicitly: a sum over all tuples of values; the bound is
  `(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1)` in both directions.
* `pilot3_spare_two`, `pilot5_spare_two` - bench profiles:
  `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` and the same with `2^128`.
* `spare_counts`, `spare_drawn`, `spare_ticket`, `spare_three` - the definitions are not empty;
  the condition on tickets is needed to derive the premise.

Values on all blocks:

* `spare_le` - the count of the games of the chain is at most the number of variants for every
  tuple of values, valid or not. Nothing is required of the tuple; the chain conditions on
  the stream are not used in the proof.
* `spare_mixed` - any number of sessions, the list of tuples is split into valid ones and
  arbitrary others: to the bound `β / 2^(w+1)` is added the fraction of the other tuples in the
  list.
* `cells_taint`, `size_taint` - tuples of `t` blocks that contain a ticket are at most
  `t · k / 2^d` of all; `k` is the number of ticket blocks (`ticketCount`), `d` is the block
  length.
* `spare_two_all` - two sessions, the values in both are arbitrary blocks, the sum over all
  tuples: the bound is `(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1) + t1 · k / 2^d` in both
  directions.
* `spare_two_share`, `pilot3_spare_all`, `pilot5_spare_all` - the same when the fraction of
  tickets is at most `2^-64`: `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64` for `IC-PILOT-3` and
  `-4`, `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128 + t1 / 2^64` for `IC-PILOT-5`.
* `head_count`, `head_share` - the feature "the top `g` bits of the block are given" marks
  exactly `2^-g` of all blocks; `head_profile` - for 64 bits and a block of 1024 bytes the
  condition of the profiles is satisfiable, and with equality.
* `taint_counts`, `taint_tight`, `taint_unbounded` - small parameters: with one place the bound
  on the number of tuples with a ticket is attained (with two or more it is not tight); the
  condition on the bounded summand is needed.

## Which tuples of values are valid

In the last session, any `t` blocks. In a session with a rollover, `t` blocks among which there
are no tickets: a block for which `ctl` holds, put in the place of a spare block, would change
the marks of the control places, and the recipient who opened it would start a rollover.
Therefore, in a session with a rollover the values of the comparison world are uniform not on
all blocks but on the blocks that are not tickets (`plain ctl`). The condition on tuples does
not restrict the lists after the last session of the chain, so there are infinitely many
valid tuples; the games read only one list per session.

For the comparison with values on all blocks validity is not needed. A world with a tuple
that contains a ticket is not compared with the real world: its count is bounded above by the
number of variants, and the fraction of such tuples by the number `t · k / 2^d`. In such a world
the marks of the control places are not consistent with the blocks of the stream: this is a
summand of the sum, not a description of the device on a stream with random blocks.

## Assumptions

* As for `Rollover.sessions_tilt` for streams without spare blocks: in each sending the strategy
  reads at most `m` channels out of `m + 1`; the hash keys and the shared masks of the first
  session are uniform and unknown to the adversary; the adversary reads and modifies the data
  channel entirely; the guesses about the receipt, the stream and the strategy of the next
  session are functions of the log without the observations of the rounds and without the value
  of the receipt.
* The spare blocks are appended at the end of the stream of a session. The zero block is not a
  ticket. The marks of the control places lie in the stream without spare blocks. The strategy
  does not request blocks beyond the spare ones.
* The chains that follow one session under different logs and receipt values have the same
  condition on tuples: the number of spare blocks in each next session, and in the next session
  with a rollover that has a spare block, also the set of tickets. In `Rollover.Sessions` it may
  depend on the log and the receipt; here it does not. The values of the spare blocks of the
  next sessions do not depend on the log or on the receipt.

## What is not here

* An explicit game of the comparison world. It is given by an average over tuples of values, as
  in `Supply.toeplitz_spare`. The reading "the strategy receives a uniform string instead of the
  key" is proved by a lemma for one step of one session (`Supply.ask_average`: a sum over all
  blocks, the game `Carry.veilG`). Since V5.29, for one session of the game `Carry.carrySum`
  (`Supply.toeplitz_spare`) and strategies that request each spare block at most once and do not
  request blocks beyond the spare ones (`Ask.Once`), the comparison world is written as a game
  from start to end (`Ask.lean`). For the games of the chain in this module this is not carried
  out: in a session with a rollover the values here are blocks that are not tickets. For two
  sessions with values on all blocks (`spare_two_all`) the comparison world is written as a game
  in the module `FreshTwo.lean` (stage M59). If one spare block is requested twice under
  different pieces, the comparison world cannot be described by independent strings.
* A comparison with values on all blocks without an added term. In a session with a rollover
  the valid values are only blocks that are not tickets; then the first part of the packet
  under a spare block in the comparison world is uniform not on all strings but on a shift of
  the set `plain ctl` by the pad part of the piece. For values on all blocks (`spare_two_all`)
  the term `t1 · k / 2^d` is added to the bound. It is an upper bound on the fraction of tuples
  with a ticket; that the worlds are in fact distinguishable on such tuples is not proved. For
  `IC-PILOT-5` the term `t1 / 2^64` is larger than the rest of the bound as soon as there is at
  least one spare block, while `60r + 10q + 19r₂ + 3q₂ + 1` is smaller than `2^64`. In the last
  session the values are arbitrary blocks, and there is no added term.
* That the ticket feature of the model is the same as on the bench. In the model `ctl` is any
  function of the block; the ticket fraction `2^-64` is a condition of the profile theorems
  (`hk`). On the bench the block of a ticket begins with eight given bytes (specification,
  section 13.1); the model does not record this. The subject is tickets specifically: there are
  more control blocks on the bench, those that begin with the six bytes `IC-CTL`, but the grant
  for key supply is, for the game, an ordinary block.
* An explicit sum over all tuples for three or more sessions. For them there is `spare_mixed`:
  the list of tuples is split into valid ones and the others, and the fraction of the
  others enters the bound as it is; through the ticket fraction it is bounded only for two
  sessions.
* The games of the device `Compose.lean`. Here the key supply is a spare zero block standing in
  the stream of a model game. For a game of the device to whose stream spare blocks are appended,
  the same is proved in `Handout.lean`. For a supply block that the device would compose on
  request there is no comparison world.
* Statements about authenticity. This is a comparison of two worlds; how often a forgery is
  accepted in a chain is bounded by `ChainBad.chain_bad`. For streams with zero spare blocks
  this is stated in `Handout.lean` (`Handout.bad_spare`, `Handout.spare_two_bad`).
* What another cipher does with the key; the parts of the key and the identifiers; the
  bench program.
* The observations of the rounds in the arguments of the next session, and sessions with data in
  both directions: the same boundaries as in `Rollover.lean`.
-/
namespace Retry
namespace Spare

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize modifyAt_length
  cellsSum_congr cellsSum_mass cellsSum_len)
open Retry.Data
open Retry.Resume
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

/-! ## Stream with spare blocks -/

section Streams

variable {d : Nat}

/-- Blocks that are not tickets: all blocks of `d` bits for which `ctl` is false. The values of
the spare blocks of the comparison world in a session with a rollover are taken from here. -/
def plain (ctl : BitVec d → Bool) : List (BitVec d) := (words d).filter (fun x => !ctl x)

theorem mem_plain (ctl : BitVec d → Bool) (x : BitVec d) (h : x ∈ plain ctl) :
    ctl x = false := by
  have hb := (List.mem_filter.mp h).2
  cases hc : ctl x with
  | false => rfl
  | true =>
    rw [hc] at hb
    exact Bool.noConfusion hb

theorem zeros_len (d t : Nat) : (zeros d t).length = t := List.length_replicate

/-- Zero blocks are not tickets if the zero block is not a ticket. -/
theorem zeros_plain (ctl : BitVec d → Bool) (hz : ctl 0 = false) (t : Nat) :
    ∀ y, y ∈ zeros d t → ctl y = false := fun y hy => by
  rw [List.eq_of_mem_replicate hy]
  exact hz

/-- Blocks appended to a stream do not change the marks of the control places if none of them is
a ticket and all the marks lie in the original stream. -/
theorem link_app (codes : List (BitVec d)) (ctl : BitVec d → Bool) (tk : Nat → Bool)
    (link : ∀ j x, codes[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codes.length) (xs : List (BitVec d))
    (hx : ∀ y, y ∈ xs → ctl y = false) :
    ∀ j x, (codes ++ xs)[j]? = some x → ctl x = tk j := by
  intro j x h
  by_cases lt : j < codes.length
  · rw [List.getElem?_append_left lt] at h
    exact link j x h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at h
    rw [hx x (List.mem_of_getElem? h)]
    cases hb : tk j with
    | false => rfl
    | true => exact absurd (tkIn j hb) lt

end Streams

/-! ## Summing bounds over tuples of values from given lists -/

section Bounds

/-- The same as `Supply.sum_bounds`, but the bound is needed only for elements of the
list. -/
theorem sum_bounds_mem {X : Type} (c A E : Nat) (B : X → Nat) : ∀ xs : List X,
    (∀ x, x ∈ xs → c * A ≤ c * B x + E ∧ c * B x ≤ c * A + E) →
    c * (xs.length * A) ≤ c * mass xs B + xs.length * E ∧
      c * mass xs B ≤ c * (xs.length * A) + xs.length * E
  | [], _ => by
    show c * (0 * A) ≤ c * 0 + 0 * E ∧ c * 0 ≤ c * (0 * A) + 0 * E
    rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := sum_bounds_mem c A E B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    show c * ((xs.length + 1) * A) ≤ c * (B x + mass xs B) + (xs.length + 1) * E ∧
      c * (B x + mass xs B) ≤ c * ((xs.length + 1) * A) + (xs.length + 1) * E
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
    exact ⟨by omega, by omega⟩

/-- The tuple `xs` is drawn from the lists: one element from `conc s0` for each symbol `s0` of the
list `ss`, in the same order. -/
def Drawn {S C : Type} (conc : S → List C) : List C → List S → Prop
  | [], [] => True
  | x :: xs, s0 :: ss => x ∈ conc s0 ∧ Drawn conc xs ss
  | _, _ => False

/-- The same as `Supply.cells_bounds`, but the bound is needed only for tuples each element of
which is drawn from its own list `conc`. -/
theorem cells_bounds_mem {S C : Type} (conc : S → List C) (c A E : Nat) :
    ∀ (ss : List S) (B : List C → Nat),
      (∀ xs, Drawn conc xs ss → c * A ≤ c * B xs + E ∧ c * B xs ≤ c * A + E) →
      c * (cellsSize conc ss * A) ≤ c * cellsSum conc ss B + cellsSize conc ss * E ∧
        c * cellsSum conc ss B ≤ c * (cellsSize conc ss * A) + cellsSize conc ss * E
  | [], B, h => by
    show c * (1 * A) ≤ c * B [] + 1 * E ∧ c * B [] ≤ c * (1 * A) + 1 * E
    rw [Nat.one_mul, Nat.one_mul]
    exact h [] trivial
  | s0 :: ss, B, h => by
    have inner := fun (x : C) (hx : x ∈ conc s0) =>
      cells_bounds_mem conc c A E ss (fun xs => B (x :: xs))
        (fun xs hf => h (x :: xs) (And.intro hx hf))
    have outer := sum_bounds_mem c (cellsSize conc ss * A) (cellsSize conc ss * E)
      (fun x => cellsSum conc ss (fun xs => B (x :: xs))) (conc s0) inner
    have e1 : (conc s0).length * cellsSize conc ss * A =
        (conc s0).length * (cellsSize conc ss * A) := Nat.mul_assoc _ _ _
    have e2 : (conc s0).length * cellsSize conc ss * E =
        (conc s0).length * (cellsSize conc ss * E) := Nat.mul_assoc _ _ _
    show c * ((conc s0).length * cellsSize conc ss * A) ≤
        c * mass (conc s0) (fun x => cellsSum conc ss (fun xs => B (x :: xs))) +
          (conc s0).length * cellsSize conc ss * E ∧
      c * mass (conc s0) (fun x => cellsSum conc ss (fun xs => B (x :: xs))) ≤
        c * ((conc s0).length * cellsSize conc ss * A) +
          (conc s0).length * cellsSize conc ss * E
    rw [e1, e2]
    exact outer

/-- A tuple drawn from one and the same list `L`, one element for each of `t` indices: its length
is `t`, and all its elements lie in `L`. -/
theorem drawn_const {C : Type} (L : List C) : ∀ (xs : List C) (t : Nat),
    Drawn (fun _ : Nat => L) xs (List.replicate t 0) → xs.length = t ∧ ∀ y, y ∈ xs → y ∈ L
  | [], 0, _ => ⟨rfl, fun _ h => nomatch h⟩
  | [], _+1, h => False.elim h
  | _ :: _, 0, h => False.elim h
  | x :: xs, t+1, h => by
    have h' : x ∈ L ∧ Drawn (fun _ : Nat => L) xs (List.replicate t 0) := h
    have ih := drawn_const L xs t h'.2
    refine ⟨congrArg (· + 1) ih.1, fun y hy => ?_⟩
    cases hy with
    | head => exact h'.1
    | tail _ hm => exact ih.2 y hm

end Bounds

/-! ## Chain of sessions with spare blocks -/

section Chain

variable {s w : Nat}

/-- Values of the spare blocks of the whole chain: one list per session, the first session
first. -/
abbrev Spares (s : Nat) : Type := List (List (BitVec (8 * (s+1))))

/-- A chain of sessions of the Toeplitz profile to whose streams spare blocks are appended.

The first world is single: in each session `t` zero blocks are appended to the stream `codes0`.
A packet under a zero block shows the pad part of the piece, which is everything the keys
supplied to another cipher are cut from. The second world is specific to each tuple of
values `xss`: in each session the values of the spare blocks of that session are appended to the
stream `codes1`; the first list of `xss` is for this session, the rest for the next ones. The
condition `V` says which tuples are valid.

* `last` - the last session, the game `Carry.carryGame`. Any tuple of `t` blocks is valid.
  The streams without spare blocks have the same length (`hlen`; in
  `Rollover.Sessions.last` the same shape). The bound is `19r + 3q`.
* `roll` - a session with a rollover by ticket and receipt, the game `Rollover.chainGame`; it is
  followed by a chain of `n` sessions, specific to each log and each receipt value (`next`).
  A tuple of `t` blocks among which there are no tickets (`ctl` false) is valid if the
  remaining lists are valid for the next sessions. The conditions are those of
  `Rollover.Sessions.roll` for streams without spare blocks, and in addition: the zero block is
  not a ticket (`hz`); the marks of the control places lie in the stream without spare blocks
  (`tkIn`); the strategy does not request blocks beyond the spare ones (`sk`). The number of
  named pieces here is `tr`. The bound is
  `2 · (19r + 3q) + (β + γ) + 2 · (5r + q) + 2 · (6r + q)`.

The chains that follow one session under different logs and receipt values have the same:
number of sessions, number of routes of the first of them, number of initial masks, number of
variants, bound, and condition on tuples; hence also the number of spare blocks in each next
session, and in the next session with a rollover that has a spare block also the set of tickets
(`ctl`). In `Rollover.Sessions` it may depend on the log and the receipt; here it does not. The
spare blocks are appended at the end of the stream; the values of the spare blocks of the next
sessions do not depend on the log or on the receipt. The condition on tuples reads one list per
session and does not restrict the lists after the last session. The strategy, the test and the
rollover rule are the same in the two worlds; the streams without spare blocks, the payoffs of
leaves and the continuations are specific to each world. -/
inductive SpareChain (s w : Nat) :
    Nat → Nat → Nat → FromSecret w → (Spares s → FromSecret w) → (Spares s → Prop) →
      Nat → Nat → Prop
  | last {m : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (p : Nat) {e r q : Nat}
      (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete)
      (T : List (Event (8 * (s+1)) (w+1) (w+1) (w+1) m) → Bool) (M : Nat)
      (C0 C1 : List Bool → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
      (b0 : ∀ kd, Bounded M (C0 kd)) (b1 : ∀ kd, Bounded M (C1 kd)) :
      SpareChain s w 1 m p
        (fun kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes0 ++ zeros (8 * (s+1)) t) M T (C0 kd) k p P pool)
        (fun xss kd k pool => carryGame (Toeplitz.hash (w+1)) (Toeplitz.hash (w+1) kd)
          (codes1 ++ xss.headD []) M T (C1 kd) k p P pool)
        (fun xss => (xss.headD []).length = t)
        (M * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (19 * r + 3 * q)
  | roll {m m' n : Nat} (codes0 codes1 : List (BitVec (8 * (s+1))))
      (hlen : codes0.length = codes1.length) (t : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat)
      (hw : p + 2 * R ≤ 2^(8 * (s+1))) (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool)
      (hz : ctl 0 = false)
      (link0 : ∀ j x, codes0[j]? = some x → ctl x = tk j)
      (link1 : ∀ j x, codes1[j]? = some x → ctl x = tk j)
      (tkIn : ∀ j, tk j = true → j < codes1.length)
      {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
      (inc : P0.Incomplete) (sk : SkipsFrom (codes1.length + t) P0) (res : Reserved R P0)
      (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
      (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
      (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
      (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
      (Γ0 : Log s w m → List Bool → FromSecret w)
      (Γ1 : Spares s → Log s w m → List Bool → FromSecret w) (Vn : Spares s → Prop)
      (N β : Nat)
      (next : ∀ ℓ z, SpareChain s w n m' p2 (Γ0 ℓ z) (fun xss => Γ1 xss ℓ z) Vn N β)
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
      (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
      SpareChain s w (n+1) m p
        (chainGame (codes0 ++ zeros (8 * (s+1)) t) (List.range R)
          (fun kd => badLeaf (B0 kd) (splitLeaf (A0 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H0
              (nextPay p2 (benchBits s w p2 rest) F Γ0) Rf))) N C0 p (annotate R tk P0))
        (fun xss => chainGame (codes1 ++ xss.headD []) (List.range R)
          (fun kd => badLeaf (B1 kd) (splitLeaf (A1 kd)
            (rollLeaf ctl (List.range R) p tr
              (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H1
              (nextPay p2 (benchBits s w p2 rest) F (Γ1 xss.tail)) Rf))) N C1 p
          (annotate R tk P0))
        (fun xss => (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
          Vn xss.tail)
        (N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
        (2 * (19 * r + 3 * q) + (β + γ) + 2 * (5 * r + q) + 2 * (6 * r + q))

/-- The premise of the lemma `Rollover.sessions_spare` for a chain with spare blocks. For every
valid tuple of values `xss` the pair "first world, second world with these values" is a
chain `Rollover.Sessions` with the same number of variants and the same bound, and the same
holds for the pair in the reverse order. -/
theorem spare_valid : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V : Spares s → Prop} {N β : Nat}, SpareChain s w n m p Γ0 Γ1 V N β →
    ∀ xss : Spares s, V xss →
      Sessions s w n m p Γ0 (Γ1 xss) N β ∧ Sessions s w n m p (Γ1 xss) Γ0 N β
  | _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p P inc T M C0 C1 b0 b1, xss, hv => by
    have hv' : (xss.headD []).length = t := hv
    have e0 : (codes0 ++ zeros (8 * (s+1)) t).length = (codes1 ++ xss.headD []).length := by
      rw [List.length_append, List.length_append, zeros_len, hlen, hv']
    exact ⟨.last _ _ (sameShape_of_length _ _ e0) p P inc T M C0 C1 b0 b1,
      .last _ _ (sameShape_of_length _ _ e0.symm) p P inc T M C1 C0 b1 b0⟩
  | _, _, _, _, _, _, _, _, .roll codes0 codes1 hlen t R tr ht p hw tk ctl hz link0 link1 tkIn
      hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn N β next H0 H1 h0 h1 Rf hR A0
      A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1, xss, hv => by
    have hv' : (xss.headD []).length = t ∧ (∀ y, y ∈ xss.headD [] → ctl y = false) ∧
        Vn xss.tail := hv
    have ih := fun ℓ z => spare_valid (next ℓ z) xss.tail hv'.2.2
    have l0 : (codes0 ++ zeros (8 * (s+1)) t).length = codes1.length + t := by
      rw [List.length_append, zeros_len, hlen]
    have l1 : (codes1 ++ xss.headD []).length = codes1.length + t := by
      rw [List.length_append, hv'.1]
    have tkIn0 : ∀ j, tk j = true → j < codes0.length := fun j hj => by
      rw [hlen]
      exact tkIn j hj
    have k0 := link_app codes0 ctl tk link0 tkIn0 (zeros (8 * (s+1)) t)
      (zeros_plain ctl hz t)
    have k1 := link_app codes1 ctl tk link1 tkIn (xss.headD []) hv'.2.1
    have in0 : ∀ j, tk j = true → j < (codes0 ++ zeros (8 * (s+1)) t).length := fun j hj => by
      rw [l0]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have in1 : ∀ j, tk j = true → j < (codes1 ++ xss.headD []).length := fun j hj => by
      rw [l1]
      exact Nat.lt_of_lt_of_le (tkIn j hj) (Nat.le_add_right _ _)
    have sk0 : SkipsFrom (codes0 ++ zeros (8 * (s+1)) t).length P0 := by
      rw [l0]
      exact sk
    have sk1 : SkipsFrom (codes1 ++ xss.headD []).length P0 := by
      rw [l1]
      exact sk
    exact ⟨.roll _ _ (l0.trans l1.symm) R tr ht p hw tk ctl k0 k1 in1 hr P0 inc sk1 res p2 rest
        κ fit F hF gs a γ len hγ Γ0 (Γ1 xss.tail) N β (fun ℓ z => (ih ℓ z).1) H0 H1 h0 h1 Rf
        hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1,
      .roll _ _ (l1.trans l0.symm) R tr ht p hw tk ctl k1 k0 in0 hr P0 inc sk0 res p2 rest κ
        fit F hF gs a γ len hγ (Γ1 xss.tail) Γ0 N β (fun ℓ z => (ih ℓ z).2) H1 H0 h1 h0 Rf hR
        A1 A0 B1 B0 a1 a0 bb1 bb0 C1 C0 b1 b0⟩

/-- The reverse side of the averaging lemma: if every game of the family is bounded against the
game `Γ0`, then the sum of their counts multiplied by `2^(w+1)` is at most the count of `Γ0`
multiplied by `2^(w+1)` and by the length of the list, plus `β · N` multiplied by the number of
secrets and by the length of the list. Like `Rollover.spare_tilt`, this is a property of sums. -/
theorem spare_back {X : Type} (xs : List X) (p : Nat) (Γ0 : FromSecret w)
    (Γ1 : X → FromSecret w) (N β : Nat) (h : ∀ x, SecTilt s w p (Γ1 x) Γ0 N β) :
    2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x)) ≤
      2^(w+1) * (xs.length * secSum s w p Γ0) +
        xs.length * (β * (N * secCount s w p)) := by
  have af := mass_affine xs (2^(w+1)) (2^(w+1)) (β * (N * secCount s w p))
    (fun x => secSum s w p (Γ1 x)) (fun _ => secSum s w p Γ0) (fun x => (h x).tilt)
  rw [mass_const] at af
  exact af

/-- Keys of another cipher in a chain of any number of sessions. For a chain with spare
blocks and any list `xs` of valid tuples of values, the fraction of "yes" in the world in
which the spare blocks are zero and the packets under them show the pad parts of pieces, and the
mean fraction over the list in the worlds in which the values of the tuple stand at the places
of the spare blocks, differ by at most `β / 2^(w+1)` in both directions. Here `β` is the bound
of the chain: `19r + 3q` for the last session and `60r + 10q + γ` for each session with a
rollover.

The premise of `Rollover.sessions_spare` is not assumed here but derived (`spare_valid`). The
list `xs` is arbitrary; a repeated tuple works as a weight. The condition on tuples does not
restrict the lists after the last session, so there are infinitely many valid tuples. For
the average to be an average over uniform independent values, `xs` must contain each valid
tuple exactly once out of exactly `n` lists; in a session with a rollover these are values
uniform on the blocks that are not tickets. An explicit sum of this form is proved for two
sessions: `spare_two`. -/
theorem spare_chain {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V : Spares s → Prop} {N β : Nat} (hc : SpareChain s w n m p Γ0 Γ1 V N β)
    (xs : List {xss : Spares s // V xss}) :
    2^(w+1) * (xs.length * secSum s w p Γ0) ≤
        2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) +
          xs.length * (β * (N * secCount s w p)) ∧
      2^(w+1) * mass xs (fun x => secSum s w p (Γ1 x.val)) ≤
        2^(w+1) * (xs.length * secSum s w p Γ0) +
          xs.length * (β * (N * secCount s w p)) :=
  ⟨sessions_spare xs (Γ1 := fun x => Γ1 x.val)
      (fun x => (spare_valid hc x.val x.property).1),
    spare_back xs p Γ0 (fun x => Γ1 x.val) N β
      (fun x => sessions_tilt (spare_valid hc x.val x.property).2)⟩

end Chain

/-! ## Two sessions explicitly; bench profiles -/

section Two

variable {s w m m2 : Nat}

/-- The game of two sessions with a rollover by ticket and receipt from the secret of the first
session, to whose streams spare blocks are appended: `xs` to the stream of the first session
`codesA`, `ys` to the stream of the second session `codesB`. This is the game
`Rollover.chainGame` of the theorem `Rollover.toeplitz_rollover` on the streams `codesA ++ xs`
and `codesB ++ ys`. -/
def twoGame (codesA codesB xs ys : List (BitVec (8 * (s+1)))) (R tr p : Nat) (tk : Nat → Bool)
    (ctl : BitVec (8 * (s+1)) → Bool) (p2 rest : Nat)
    (F : Log s w m → List Bool → List Bool) (gs : Log s w m → List (List Bool))
    (H : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat)
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m) (M : Nat)
    (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2) {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (C : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m) {e r q : Nat}
    (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) : FromSecret w :=
  chainGame (codesA ++ xs) (List.range R)
    (fun kd => badLeaf (B kd) (splitLeaf (A kd)
      (rollLeaf ctl (List.range R) p tr (fun ℓ => maskedRho (benchBits s w p2 rest) (F ℓ)) gs H
        (nextPay p2 (benchBits s w p2 rest) F (carryNext (codesB ++ ys) M T D p2 P2)) Rf)))
    (secondSize s w m2 M e2) C p (annotate R tk P0)

/-- Keys of another cipher in two sessions with a rollover. To the stream of the first
session `t1` spare blocks are appended, to the stream of the second `t2`.

* Real world: the spare blocks are zero. A packet under a zero block shows the strategy and the
  log the pad part of the piece (`Carry.seal_zero`): this is the key supply.
* Comparison world: values stand at the places of the spare blocks. The count is summed over all
  tuples: in the first session over tuples of `t1` blocks that are not tickets (`plain ctl`), in
  the second over tuples of `t2` arbitrary blocks. That is, the values are uniform on their
  sets, independent of each other and of everything else in the game.

Statement: the fraction of "yes" in the real world and the mean fraction over tuples in the
comparison world differ by at most `(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1)` in both
directions, that is, by the bound of `Rollover.toeplitz_rollover`. The streams without spare
blocks of the two worlds may differ (`codesA0`, `codesA1` of the same length with tickets in the
same places; `codesB0`, `codesB1` of the same length).

The conditions are those of `Rollover.toeplitz_rollover` for streams without spare blocks, and
in addition: the zero block is not a ticket (`hz`); the marks of the control places lie in the
stream without spare blocks (`tkIn`); the strategy of the first session does not request blocks
beyond the spare ones (`sk`); the payoff `B1` is bounded (`bb1`); the streams of the second
session without spare blocks have the same length (`hlenB`). In the statement the factors
`cellsSize` are the number of tuples in the first and in the second session.

In the first session this is not a comparison with "a uniform string in place of the key": the
values are only blocks that are not tickets, and the first part of the packet under a spare
block in the comparison world depends on the pad part of the piece. -/
theorem spare_two (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize s w m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize s w m2 M e2)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(w+1) * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
            R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0 P0))) ≤
      2^(w+1) * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1
              M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
                2 * (6 * r + q)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1
            M T D1 P2 C1 P0))) ≤
      2^(w+1) * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
              (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
                2 * (6 * r + q)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) := by
  have chain := SpareChain.roll (s := s) (w := w) (n := 1) (m' := m2) codesA0 codesA1 hlenA t1
    R tr ht p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ
    (carryNext (codesB0 ++ zeros (8 * (s+1)) t2) M T D0 p2 P2)
    (fun xss => carryNext (codesB1 ++ xss.headD []) M T D1 p2 P2)
    (fun xss => (xss.headD []).length = t2) (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ z => SpareChain.last codesB0 codesB1 hlenB t2 p2 (P2 ℓ z) (inc2 ℓ z) (T ℓ z) M
      (D0 ℓ z) (D1 ℓ z) (d0 ℓ z) (d1 ℓ z))
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  have each : ∀ xs ys : List (BitVec (8 * (s+1))), xs.length = t1 →
      (∀ y, y ∈ xs → ctl y = false) → ys.length = t2 →
      SecTilt s w p
          (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2) R tr p tk ctl
            p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0 P0)
          (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1 M T D1 P2 C1
            P0)
          (secondSize s w m2 M e2 *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
          (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
            2 * (6 * r + q)) ∧
        SecTilt s w p
          (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1 M T D1 P2 C1
            P0)
          (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2) R tr p tk ctl
            p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0 P0)
          (secondSize s w m2 M e2 *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)
          (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
            2 * (6 * r + q)) := fun xs ys hx hp hy => by
    have both := spare_valid chain [xs, ys] ⟨hx, hp, hy⟩
    exact ⟨sessions_tilt both.1, sessions_tilt both.2⟩
  refine cells_bounds_mem (fun _ : Nat => plain ctl) (2^(w+1)) _ _ (List.replicate t1 0) _
    (fun xs hd => ?_)
  have dx := drawn_const (plain ctl) xs t1 hd
  exact cells_bounds (fun _ : Nat => words (8 * (s+1))) (2^(w+1)) _ _ (List.replicate t2 0) _
    (fun ys hl => by
      rw [List.length_replicate] at hl
      have ee := each xs ys dx.1 (fun y hy => mem_plain ctl y (dx.2 y hy)) hl
      exact ⟨ee.1.tilt, ee.2.tilt⟩)

end Two

section Profiles

variable {m m2 : Nat}

/-- Keys of another cipher in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of
routes `m + 1` is arbitrary): block of 1024 bytes, tags of 64 bits, three named pieces, eight
masks of the second session, a receipt of 192 bits, eight guesses of the adversary. The fraction
of "yes" in the world in which the spare blocks are zero and the packets under them show the pad
parts of pieces, and the mean fraction over tuples of values of the spare blocks, differ by at
most `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^64` in both directions. In the first session the values
are blocks that are not tickets, in the second arbitrary ones. A special case of
`spare_two`. -/
theorem pilot3_spare_two (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (T : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log 1023 63 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (Rf : Log 1023 63 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
          secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
            (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
            P0))) ≤
      2^64 * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
            secSum 1023 63 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 7104 F gs H1 Rf A1
              B1 M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                    m)^e *
                secCount 1023 63 p))) ∧
    2^64 * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
          secSum 1023 63 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 7104 F gs H1 Rf A1
            B1 M T D1 P2 C1 P0))) ≤
      2^64 * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
              (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1)
                    m)^e *
                secCount 1023 63 p))) := by
  have h := spare_two (s := 1023) (w := 63) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R
    3 hR3 p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8
    1 len (gamma_one 63 192 (by decide)) M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1 B0 B1
    a0 a1 bb0 bb1 C0 C1 b0 b1
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

/-- The same as `pilot3_spare_two`, for `IC-PILOT-5`: tags, masks and confirmation strings of
128 bits each, a receipt of 512 bits. The fractions differ by at most
`(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128` in both directions. -/
theorem pilot5_spare_two (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (T : Log 1023 127 m → List Bool → Log 1023 127 m2 → Bool)
    (D0 D1 : Log 1023 127 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool → VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log 1023 127 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (Rf : Log 1023 127 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 127 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
          secSum 1023 127 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
            (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 5888 F gs H0 Rf A0 B0 M T D0 P2 C0
            P0))) ≤
      2^128 * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
            secSum 1023 127 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 5888 F gs H1 Rf A1
              B1 M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
              (secondSize 1023 127 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                    m)^e *
                secCount 1023 127 p))) ∧
    2^128 * cellsSum (fun _ : Nat => plain ctl) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
          secSum 1023 127 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 5888 F gs H1 Rf A1
            B1 M T D1 P2 C1 P0))) ≤
      2^128 * (cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            secSum 1023 127 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
              (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 5888 F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => plain ctl) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1) *
              (secondSize 1023 127 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                    m)^e *
                secCount 1023 127 p))) := by
  have h := spare_two (s := 1023) (w := 127) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R
    3 hR3 p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs 8
    1 len (gamma_one 127 512 (by decide)) M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1 B0 B1
    a0 a1 bb0 bb1 C0 C1 b0 b1
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

end Profiles

/-! ## Tuples that contain a ticket -/

section Taint

/-- A sum over a list is the sum over those of its elements for which `p` holds, plus the sum
over the rest. -/
theorem mass_filter {X : Type} (xs : List X) (p : X → Bool) (f : X → Nat) :
    mass xs f = mass (xs.filter p) f + mass (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · have e1 : (x :: xs).filter p = xs.filter p := List.filter_cons_of_neg (by simp [hp])
      have e2 : (x :: xs).filter (fun x => !p x) = x :: xs.filter (fun x => !p x) :=
        List.filter_cons_of_pos (by simp [hp])
      rw [e1, e2, mass_cons, mass_cons, ih]
      omega
    · have e1 : (x :: xs).filter p = x :: xs.filter p := List.filter_cons_of_pos hp
      have e2 : (x :: xs).filter (fun x => !p x) = xs.filter (fun x => !p x) :=
        List.filter_cons_of_neg (by simp [hp])
      rw [e1, e2, mass_cons, mass_cons, ih]
      omega

/-- A list splits into the elements for which `p` holds and the rest. -/
theorem length_filter {X : Type} (xs : List X) (p : X → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length := by
  have h := mass_filter xs p (fun _ => 1)
  rw [mass_const, mass_const, mass_const] at h
  omega

/-- The length of a filtered list as a sum of ones. -/
theorem filter_mass {X : Type} (xs : List X) (p : X → Bool) :
    (xs.filter p).length = mass xs (fun x => if p x = true then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · rw [List.filter_cons_of_neg (by simp [hp]), mass_cons, ih]
      simp [hp]
    · rw [List.filter_cons_of_pos hp, mass_cons, ← ih]
      simp [hp, Nat.add_comm]

/-- The sum over tuples all of whose values are drawn from a filtered list is at most the sum
over tuples drawn from the whole list. -/
theorem cells_sub {C : Type} (L : List C) (p : C → Bool) : ∀ (t : Nat) (F : List C → Nat),
    cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0) F ≤
      cellsSum (fun _ : Nat => L) (List.replicate t 0) F
  | 0, _ => Nat.le_refl _
  | t+1, F => by
    show mass (L.filter (fun x => !p x)) (fun x =>
        cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0)
          (fun xs => F (x :: xs))) ≤
      mass L (fun x => cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs)))
    have inner := mass_mono (L.filter (fun x => !p x))
      (fun x => cells_sub L p t (fun xs => F (x :: xs)))
    have outer := mass_filter L p
      (fun x => cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs)))
    omega

/-- Tuples that contain a marked value. Let the values of each of the `t` places of a tuple be
drawn from a list `L`, and let `p` mark some of the values (tickets). If the summand `F` is at
most `B` on every list of values, of any length, then the sum over all tuples exceeds the sum
over tuples without marked values by at most `t · k · W · B / |L|`, where `k` is the number of
marked values in `L` and `W` is the number of all tuples. The statement is multiplied by `|L|`
so as not to divide.

In fractions: the tuples that contain a marked value are at most `t · k / |L|` of all. -/
theorem cells_taint {C : Type} (L : List C) (p : C → Bool) (B : Nat) :
    ∀ (t : Nat) (F : List C → Nat), (∀ xs, F xs ≤ B) →
      L.length * cellsSum (fun _ : Nat => L) (List.replicate t 0) F ≤
        L.length * cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0) F +
          t * ((L.filter p).length * (cellsSize (fun _ : Nat => L) (List.replicate t 0) * B))
  | 0, _, _ => Nat.le_add_right _ _
  | t+1, F, hF => by
    show L.length * mass L (fun x =>
        cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs))) ≤
      L.length * mass (L.filter (fun x => !p x)) (fun x =>
          cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0)
            (fun xs => F (x :: xs))) +
        (t+1) * ((L.filter p).length *
          ((L.length * cellsSize (fun _ : Nat => L) (List.replicate t 0)) * B))
    have gp := mass_affine (L.filter (fun x => !p x)) L.length L.length
      (t * ((L.filter p).length * (cellsSize (fun _ : Nat => L) (List.replicate t 0) * B)))
      (fun x => cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs)))
      (fun x => cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0)
        (fun xs => F (x :: xs)))
      (fun x => cells_taint L p B t (fun xs => F (x :: xs)) (fun xs => hF (x :: xs)))
    have bp := mass_mono (L.filter p) (fun x => Confirm.Loss.cellsSum_le (fun _ : Nat => L)
      (List.replicate t 0) (fun xs => F (x :: xs)) B (fun xs => hF (x :: xs)))
    rw [mass_const] at bp
    have sp := mass_filter L p
      (fun x => cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs)))
    have gl : (L.filter (fun x => !p x)).length ≤ L.length := by
      have := length_filter L p
      omega
    rw [sp]
    generalize mass (L.filter p) (fun x =>
      cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs))) = mb at *
    generalize mass (L.filter (fun x => !p x)) (fun x =>
      cellsSum (fun _ : Nat => L) (List.replicate t 0) (fun xs => F (x :: xs))) = mg at *
    generalize mass (L.filter (fun x => !p x)) (fun x =>
      cellsSum (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0)
        (fun xs => F (x :: xs))) = mgg at *
    generalize cellsSize (fun _ : Nat => L) (List.replicate t 0) = W at *
    generalize (L.filter (fun x => !p x)).length = g at *
    generalize (L.filter p).length = k at *
    generalize L.length = D at *
    have eX : k * ((D * W) * B) = D * (k * (W * B)) := by ac_rfl
    have h1 : D * mb ≤ D * (k * (W * B)) := Nat.mul_le_mul_left D bp
    have h2 : g * (t * (k * (W * B))) ≤ D * (t * (k * (W * B))) := Nat.mul_le_mul_right _ gl
    have e2 : D * (t * (k * (W * B))) = t * (D * (k * (W * B))) := by ac_rfl
    rw [eX, Nat.succ_mul, Nat.mul_add]
    omega

/-- The number of tuples without marked values is at most the number of all tuples. -/
theorem size_sub {C : Type} (L : List C) (p : C → Bool) (t : Nat) :
    cellsSize (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0) ≤
      cellsSize (fun _ : Nat => L) (List.replicate t 0) := by
  have h := cells_sub L p t (fun _ => 1)
  rw [Confirm.Loss.cellsSum_const, Confirm.Loss.cellsSum_const, Nat.mul_one, Nat.mul_one] at h
  exact h

/-- The tuples that contain a marked value are at most `t · k / |L|` of all: the number of all
tuples multiplied by `|L|` is at most the number of tuples without marked values multiplied by
`|L|`, plus `t · k` multiplied by the number of all tuples. -/
theorem size_taint {C : Type} (L : List C) (p : C → Bool) (t : Nat) :
    L.length * cellsSize (fun _ : Nat => L) (List.replicate t 0) ≤
      L.length * cellsSize (fun _ : Nat => L.filter (fun x => !p x)) (List.replicate t 0) +
        t * ((L.filter p).length * cellsSize (fun _ : Nat => L) (List.replicate t 0)) := by
  have h := cells_taint L p 1 t (fun _ => 1) (fun _ => Nat.le_refl 1)
  rw [Confirm.Loss.cellsSum_const, Confirm.Loss.cellsSum_const, Nat.mul_one, Nat.mul_one] at h
  exact h

/-- The arithmetic of the passage from tuples without marked values to all tuples, first side.
The letters: `c` is `2^(w+1)`, `D` is the number of all values, `k` the number of marked ones,
`t` the number of places; `P` and `W` are the number of tuples without marked values and of all
tuples, `G` and `A` the sums over them; `W2` is the number of tuples of the second session, `R`
is the count of the first world, `NC` its largest value, `β` the bound for tuples without
marked values. -/
theorem taint_up (c D P W W2 R G A β NC t k : Nat)
    (hi : c * (P * (W2 * R)) ≤ c * G + P * (W2 * (β * NC))) (hGA : G ≤ A) (hPW : P ≤ W)
    (hW : D * W ≤ D * P + t * (k * W)) (hR : R ≤ NC) :
    D * (c * (W * (W2 * R))) ≤
      D * (c * A) + W * (W2 * ((D * β + c * (t * k)) * NC)) := by
  have s1 : D * (c * (W * (W2 * R))) = (D * W) * (c * (W2 * R)) := by ac_rfl
  have s2 : (D * W) * (c * (W2 * R)) ≤ (D * P + t * (k * W)) * (c * (W2 * R)) :=
    Nat.mul_le_mul_right _ hW
  have s3 : (D * P + t * (k * W)) * (c * (W2 * R)) =
      D * (c * (P * (W2 * R))) + t * (k * W) * (c * (W2 * R)) := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have s4 := Nat.mul_le_mul_left D hi
  rw [Nat.mul_add] at s4
  have s5 : D * (c * G) ≤ D * (c * A) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left c hGA)
  have s6 : D * (P * (W2 * (β * NC))) ≤ D * (W * (W2 * (β * NC))) :=
    Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hPW)
  have s7 : t * (k * W) * (c * (W2 * R)) ≤ t * (k * W) * (c * (W2 * NC)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left c (Nat.mul_le_mul_left W2 hR))
  have s8 : W * (W2 * ((D * β + c * (t * k)) * NC)) =
      D * (W * (W2 * (β * NC))) + t * (k * W) * (c * (W2 * NC)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [s1, s8]
  omega

/-- The second side. -/
theorem taint_down (c D P W W2 R G A β NC t k : Nat)
    (hii : c * G ≤ c * (P * (W2 * R)) + P * (W2 * (β * NC))) (hPW : P ≤ W)
    (hAG : D * A ≤ D * G + t * (k * (W * (W2 * NC)))) :
    D * (c * A) ≤
      D * (c * (W * (W2 * R))) + W * (W2 * ((D * β + c * (t * k)) * NC)) := by
  have s1 : D * (c * A) = c * (D * A) := by ac_rfl
  have s2 := Nat.mul_le_mul_left c hAG
  rw [Nat.mul_add] at s2
  have s3 : c * (D * G) = D * (c * G) := by ac_rfl
  have s4 := Nat.mul_le_mul_left D hii
  rw [Nat.mul_add] at s4
  have s5 : D * (c * (P * (W2 * R))) ≤ D * (c * (W * (W2 * R))) :=
    Nat.mul_le_mul_left D (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ hPW))
  have s6 : D * (P * (W2 * (β * NC))) ≤ D * (W * (W2 * (β * NC))) :=
    Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hPW)
  have s7 : c * (t * (k * (W * (W2 * NC)))) = t * (k * W) * (c * (W2 * NC)) := by ac_rfl
  have s8 : W * (W2 * ((D * β + c * (t * k)) * NC)) =
      D * (W * (W2 * (β * NC))) + t * (k * W) * (c * (W2 * NC)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [s1, s8]
  omega

/-- The passage from the fraction of tickets to a number in the bound. If there are at most
`D / A2` tickets, `c = A2 · B2`, and `D` is positive, then the added term `c · t · k / D` can be
replaced by `B2 · t`: from the inequality multiplied by `D` the inequality without `D` follows. -/
theorem share_arith (c D A2 B2 k t β NC W1 W2 X Y : Nat) (hc : c = A2 * B2)
    (hk : k * A2 ≤ D) (hD : 0 < D)
    (h : D * X ≤ D * Y + W1 * (W2 * ((D * β + c * (t * k)) * NC))) :
    X ≤ Y + W1 * (W2 * ((β + B2 * t) * NC)) := by
  have s1 : c * (t * k) = B2 * t * (k * A2) := by
    rw [hc]
    ac_rfl
  have s2 : B2 * t * (k * A2) ≤ B2 * t * D := Nat.mul_le_mul_left _ hk
  have s3 : D * β + c * (t * k) ≤ D * (β + B2 * t) := by
    rw [Nat.mul_add, s1, Nat.mul_comm D (B2 * t)]
    exact Nat.add_le_add_left s2 _
  have s4 : W1 * (W2 * ((D * β + c * (t * k)) * NC)) ≤
      W1 * (W2 * ((D * (β + B2 * t)) * NC)) :=
    Nat.mul_le_mul_left W1 (Nat.mul_le_mul_left W2 (Nat.mul_le_mul_right NC s3))
  have s5 : W1 * (W2 * ((D * (β + B2 * t)) * NC)) =
      D * (W1 * (W2 * ((β + B2 * t) * NC))) := by ac_rfl
  have s6 : D * X ≤ D * (Y + W1 * (W2 * ((β + B2 * t) * NC))) := by
    rw [Nat.mul_add, ← s5]
    exact Nat.le_trans h (Nat.add_le_add_left s4 _)
  exact Nat.le_of_mul_le_mul_left s6 hD

/-- A power of two is positive. -/
theorem two_pos (n : Nat) : 0 < 2^n := Nat.two_pow_pos n

end Taint

/-! ## The count of the games of the chain is at most the number of variants for any values -/

section Bounds

variable {s w : Nat}

/-- If the count of the game is at most `N` for every secret, then the sum of the counts over all
secrets is at most `N` multiplied by the number of secrets. -/
theorem secSum_le (p : Nat) (Γ : FromSecret w) (N : Nat) (h : ∀ kd k pool, Γ kd k pool ≤ N) :
    secSum s w p Γ ≤ N * secCount s w p := by
  have a : ∀ kd k, cellsSum (mconc (w+1)) (start p) (fun pool => Γ kd k pool) ≤
      cellsSize (mconc (w+1)) (start p) * N := fun kd k => Confirm.Loss.cellsSum_le _ _ _ N (h kd k)
  have b : ∀ kd, mass (pubKeys s (w+1) w (w+1)) (fun k =>
      cellsSum (mconc (w+1)) (start p) (fun pool => Γ kd k pool)) ≤
      (pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) * N) :=
    fun kd => by
      have m := mass_mono (pubKeys s (w+1) w (w+1)) (a kd)
      rwa [mass_const] at m
  have c := mass_mono (pubDataKeys s (w+1)) b
  rw [mass_const] at c
  have e : N * secCount s w p = (pubDataKeys s (w+1)).length *
      ((pubKeys s (w+1) w (w+1)).length * (cellsSize (mconc (w+1)) (start p) * N)) := by
    unfold secCount
    ac_rfl
  rw [e]
  exact c

/-- The payoff of a leaf of a session with a rollover is at most the number of variants. There
are no conditions on the stream. -/
theorem leaf_le {m : Nat} (ctl : BitVec (8 * (s+1)) → Bool) (R p t : Nat)
    (rho : Log s w m → List (BitVec (8 * (s+1))) → List Bool)
    (gs : Log s w m → List (List Bool))
    (A B : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (H S : Log s w m → List (BitVec (8 * (s+1))) → Nat) (Rf : Log s w m → Nat) (N : Nat)
    (hA : ∀ kd e' sy air lost g st hist, A kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hB : ∀ kd e' sy air lost g st hist, B kd e' sy air lost g st hist ≤
      N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (hH : ∀ ℓ ys, H ℓ ys ≤ N) (hS : ∀ ℓ ys, S ℓ ys ≤ N) (hR : ∀ ℓ, Rf ℓ ≤ N) :
    ∀ kd e' sy air lost g st hist,
      badLeaf (B kd) (splitLeaf (A kd) (rollLeaf ctl (List.range R) p t rho gs H S Rf)) e' sy
        air lost g st hist ≤
        N * (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e' :=
  fun kd e' sy air lost g st hist => by
    show (if st.bad then _ else (if Agree.splitV st then _ else _)) ≤ _
    split
    · exact hB kd e' sy air lost g st hist
    · split
      · exact hA kd e' sy air lost g st hist
      · exact rollLeaf_le ctl _ p t rho gs H S Rf N hH hS hR e' sy air lost g st hist

/-- The count of the games of a chain with spare blocks is at most the number of variants: in the
first world and in the second world for ANY tuple of values, valid or not. The condition on
tickets is not needed here: this is an upper bound, not a comparison of worlds. -/
theorem spare_le : ∀ {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V : Spares s → Prop} {N β : Nat}, SpareChain s w n m p Γ0 Γ1 V N β →
    (∀ kd k pool, Γ0 kd k pool ≤ N) ∧ ∀ (xss : Spares s) kd k pool, Γ1 xss kd k pool ≤ N
  | _, _, _, _, _, _, _, _, .last codes0 codes1 hlen t p P inc T M C0 C1 b0 b1 =>
    ⟨fun kd k pool => carryGame_le _ _ _ _ _ _ (b0 kd) _ _ _ _,
      fun xss kd k pool => carryGame_le _ _ _ _ _ _ (b1 kd) _ _ _ _⟩
  | _, _, _, _, _, _, _, _, .roll codes0 codes1 hlen t R tr ht p hw tk ctl hz link0 link1 tkIn
      hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ Γ0 Γ1 Vn N β next H0 H1 h0 h1 Rf hR A0
      A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1 => by
    have ih := fun ℓ z => spare_le (next ℓ z)
    exact ⟨fun kd k pool => chainGame_le _ _ _ N C0 p _
        (leaf_le ctl R p tr _ gs A0 B0 H0 _ Rf N a0 bb0 h0
          (fun ℓ _ => (ih ℓ _).1 _ _ _) hR) b0 kd k pool,
      fun xss kd k pool => chainGame_le _ _ _ N C1 p _
        (leaf_le ctl R p tr _ gs A1 B1 H1 _ Rf N a1 bb1 h1
          (fun ℓ _ => (ih ℓ _).2 xss.tail _ _ _) hR) b1 kd k pool⟩

/-- A chain of any number of sessions and a list of tuples that contains invalid ones. The
list is split into valid tuples `gs` and arbitrary others `bs`. The fraction of "yes" in the
world in which the spare blocks are zero and the mean fraction over the whole list in the worlds
with values differ by at most `β / 2^(w+1)` plus the fraction of the other tuples in the list,
in both directions.

Nothing is assumed about the other tuples: they may contain tickets and lists of another length.
Their contribution is bounded above by the number of variants (`spare_le`). -/
theorem spare_mixed {n m p : Nat} {Γ0 : FromSecret w} {Γ1 : Spares s → FromSecret w}
    {V : Spares s → Prop} {N β : Nat} (hc : SpareChain s w n m p Γ0 Γ1 V N β)
    (gs : List {xss : Spares s // V xss}) (bs : List (Spares s)) :
    2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) ≤
        2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
            mass bs (fun x => secSum s w p (Γ1 x))) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) ∧
      2^(w+1) * (mass gs (fun x => secSum s w p (Γ1 x.val)) +
          mass bs (fun x => secSum s w p (Γ1 x))) ≤
        2^(w+1) * ((gs.length + bs.length) * secSum s w p Γ0) +
          ((gs.length + bs.length) * (β * (N * secCount s w p)) +
            2^(w+1) * (bs.length * (N * secCount s w p))) := by
  have le := spare_le hc
  have sc := spare_chain hc gs
  have r0 : secSum s w p Γ0 ≤ N * secCount s w p := secSum_le p Γ0 N le.1
  have mb : mass bs (fun x => secSum s w p (Γ1 x)) ≤ bs.length * (N * secCount s w p) := by
    have h := mass_mono bs (fun x => secSum_le (s := s) p (Γ1 x) N (le.2 x))
    rwa [mass_const] at h
  generalize mass gs (fun x => secSum s w p (Γ1 x.val)) = MG at *
  generalize mass bs (fun x => secSum s w p (Γ1 x)) = MB at *
  generalize secSum s w p Γ0 = R0 at *
  generalize N * secCount s w p = NC at *
  generalize 2^(w+1) = c at *
  generalize gs.length = G at *
  generalize bs.length = b at *
  have h1 : c * (b * R0) ≤ c * (b * NC) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left b r0)
  have h2 : c * MB ≤ c * (b * NC) := Nat.mul_le_mul_left c mb
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add c MG MB, Nat.add_mul]
  constructor <;> omega

end Bounds

/-! ## Values on all blocks: an added term for the fraction of tickets -/

section All

variable {s w m m2 : Nat}

/-- The number of ticket blocks: how many blocks of `d` bits `ctl` marks. The fraction of tickets
among all blocks is `ticketCount ctl / 2^d`. -/
def ticketCount {d : Nat} (ctl : BitVec d → Bool) : Nat := ((words d).filter ctl).length

/-- Keys of another cipher in two sessions with a rollover, values on ALL blocks. Like
`spare_two`, but in the first session the values of the spare blocks of the comparison world
run over all blocks, not only over blocks that are not tickets.

* The real world is the same: the spare blocks are zero, a packet under a zero block shows the
  strategy and the log the pad part of the piece.
* Comparison world: in both sessions arbitrary blocks stand at the places of the spare blocks,
  the count is summed over all tuples. That is, the values are uniform on all blocks,
  independent of each other and of everything else in the game.

Statement: the fraction of "yes" in the real world and the mean fraction over all tuples in the
comparison world differ by at most
`(60r + 10q + 19r₂ + 3q₂ + γ) / 2^(w+1) + t1 · k / 2^d` in both directions. Here `d = 8(s+1)` is
the block length, `k = ticketCount ctl` is the number of ticket blocks, `t1` is the number of
spare blocks of the first session. Both sides are multiplied by `2^d` so as not to divide.

Where the added term comes from. A tuple in which a ticket stands at the place of a spare block
of the first session violates the condition on the consistency of the marks with the blocks of
the stream: the marks of the control places lie in the stream without spare blocks (an example
is `spare_ticket`). About the world with such a tuple it is known here only that the count of
the game in it is at most the number of variants (`spare_le`); the fraction of such tuples among
all is at most `t1 · k / 2^d` (`size_taint`). The added term is an upper bound on this fraction:
that the worlds are in fact distinguishable on such tuples is not proved and not claimed. In the
world with such a tuple the marks of the control places are not consistent with the blocks of
the stream; this is a summand of the sum, not a description of the device on a stream with
random spare blocks.

The conditions are the same as in `spare_two`; there are no new ones. -/
theorem spare_two_all (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize s w m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize s w m2 M e2)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^(8 * (s+1)) * (2^(w+1) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
              (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
              P0)))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
            cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
              secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1
                B1 M T D1 P2 C1 P0)))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) +
                  2 * (5 * r + q) + 2 * (6 * r + q)) +
                2^(w+1) * (t1 * ticketCount ctl)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) ∧
    2^(8 * (s+1)) * (2^(w+1) *
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1
              B1 M T D1 P2 C1 P0)))) ≤
      2^(8 * (s+1)) * (2^(w+1) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
            (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
              secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
                (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
                P0)))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2^(8 * (s+1)) * (2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) +
                  2 * (5 * r + q) + 2 * (6 * r + q)) +
                2^(w+1) * (t1 * ticketCount ctl)) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) := by
  have two := spare_two codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R tr ht p hw tk ctl hz
    link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ M T D0 D1 P2 inc2 d0 d1
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  have chain := SpareChain.roll (s := s) (w := w) (n := 1) (m' := m2) codesA0 codesA1 hlenA t1
    R tr ht p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ
    (carryNext (codesB0 ++ zeros (8 * (s+1)) t2) M T D0 p2 P2)
    (fun xss => carryNext (codesB1 ++ xss.headD []) M T D1 p2 P2)
    (fun xss => (xss.headD []).length = t2) (secondSize s w m2 M e2) (19 * r2 + 3 * q2)
    (fun ℓ z => SpareChain.last codesB0 codesB1 hlenB t2 p2 (P2 ℓ z) (inc2 ℓ z) (T ℓ z) M
      (D0 ℓ z) (D1 ℓ z) (d0 ℓ z) (d1 ℓ z))
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  have le := spare_le chain
  have r0 : secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
      (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0 P0) ≤
      secondSize s w m2 M e2 *
          (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
        secCount s w p := secSum_le p _ _ le.1
  have fb : ∀ xs : List (BitVec (8 * (s+1))),
      cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
        secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1 M T
          D1 P2 C1 P0)) ≤
      cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
        (secondSize s w m2 M e2 *
            (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
          secCount s w p) :=
    fun xs => Confirm.Loss.cellsSum_le _ _ _ _
      (fun ys => secSum_le p _ _ (le.2 [xs, ys]))
  have hGA := cells_sub (words (8 * (s+1))) ctl t1 (fun xs =>
    cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
      secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1 M T
        D1 P2 C1 P0)))
  have hAG := cells_taint (words (8 * (s+1))) ctl _ t1 _ fb
  have hPW := size_sub (words (8 * (s+1))) ctl t1
  have hW := size_taint (words (8 * (s+1))) ctl t1
  rw [WC.words_length] at hAG hW
  unfold ticketCount
  exact ⟨taint_up _ _ _ _ _ _ _ _ _ _ _ _ two.1 hGA hPW hW r0,
    taint_down _ _ _ _ _ _ _ _ _ _ _ _ two.2 hPW hAG⟩

/-- `spare_two_all` for a known fraction of tickets. If the tickets among all blocks are at most
`2^d / A2` (`hk`) and `2^(w+1) = A2 · B2` (`hc`), then the fraction of "yes" in the real world
and the mean fraction over all tuples in the comparison world differ by at most
`(60r + 10q + 19r₂ + 3q₂ + γ + B2 · t1) / 2^(w+1)` in both directions. The other conditions are
the same as in `spare_two`. -/
theorem spare_two_share (codesA0 codesA1 : List (BitVec (8 * (s+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (s+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R tr : Nat) (ht : tr ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (s+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (s+1)) → Bool) (hz : ctl 0 = false)
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (p2 rest κ : Nat) (fit : tr * (8 * (s+1)) = benchBits s w p2 rest + κ)
    (F : Log s w m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = κ)
    (gs : Log s w m → List (List Bool)) (a γ : Nat) (len : ∀ ℓ, (gs ℓ).length ≤ a)
    (hγ : 2 * (a * 2^(w+1)) ≤ γ * 2^κ)
    (M : Nat) (T : Log s w m → List Bool → Log s w m2 → Bool)
    (D0 D1 : Log s w m → List Bool → List Bool →
      Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log s w m → List Bool → VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log s w m → List (BitVec (8 * (s+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize s w m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize s w m2 M e2)
    (Rf : Log s w m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize s w m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize s w m2 M e2 *
        (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (s+1)) (w+1) (w+1) (w+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i))
    (A2 B2 : Nat) (hc : 2^(w+1) = A2 * B2)
    (hk : ticketCount ctl * A2 ≤ 2^(8 * (s+1))) :
    2^(w+1) * (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
          secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1) (zeros (8 * (s+1)) t2)
            R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0 P0))) ≤
      2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
            secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1
              M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
                2 * (6 * r + q) + B2 * t1) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) ∧
    2^(w+1) * cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) (fun ys =>
          secSum s w p (twoGame codesA1 codesB1 xs ys R tr p tk ctl p2 rest F gs H1 Rf A1 B1
            M T D1 P2 C1 P0))) ≤
      2^(w+1) * (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            secSum s w p (twoGame codesA0 codesB0 (zeros (8 * (s+1)) t1)
              (zeros (8 * (s+1)) t2) R tr p tk ctl p2 rest F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (s+1))) (List.replicate t2 0) *
            ((2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + γ) + 2 * (5 * r + q) +
                2 * (6 * r + q) + B2 * t1) *
              (secondSize s w m2 M e2 *
                  (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e *
                secCount s w p))) := by
  have all := spare_two_all codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2 R tr ht p hw tk ctl
    hz link0 link1 tkIn hr P0 inc sk res p2 rest κ fit F hF gs a γ len hγ M T D0 D1 P2 inc2 d0 d1
    H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1 bb0 bb1 C0 C1 b0 b1
  exact ⟨share_arith _ _ _ _ _ _ _ _ _ _ _ _ hc hk (two_pos _) all.1,
    share_arith _ _ _ _ _ _ _ _ _ _ _ _ hc hk (two_pos _) all.2⟩

end All

section ProfilesAll

variable {m m2 : Nat}

/-- Keys of another cipher in two sessions of `IC-PILOT-3` (and `IC-PILOT-4`: the number of
routes `m + 1` is arbitrary), values on all blocks. The conditions of `pilot3_spare_two` and one
more: the tickets among all blocks are at most the fraction `2^-64` (`hk`). The fraction of
"yes" in the world in which the spare blocks are zero and the packets under them show the pad
parts of pieces, and the mean fraction over all tuples of values (arbitrary blocks in both
sessions), differ by at most `(60r + 10q + 19r₂ + 3q₂ + 1 + t1) / 2^64` in both directions; `t1`
is the number of spare blocks of the first session. A special case of `spare_two_all`.

The condition `hk` holds with equality for the feature "64 given bits of the block"
(`head_profile`). On the bench the block of a ticket begins with eight given bytes
(specification, section 13.1); that the feature of the model is the same as on the bench is not
stated as a theorem. -/
theorem pilot3_spare_all (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (hk : ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)))
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 63 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 192)
    (gs : Log 1023 63 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (T : Log 1023 63 m → List Bool → Log 1023 63 m2 → Bool)
    (D0 D1 : Log 1023 63 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 63 m → List Bool → VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log 1023 63 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 63 m2 M e2)
    (Rf : Log 1023 63 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 63 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 63 m2 M e2 *
        (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (63+1) (63+1) (63+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^64 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
          secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
            (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
            P0))) ≤
      2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
            secSum 1023 63 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 7104 F gs H1 Rf A1
              B1 M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
                secCount 1023 63 p))) ∧
    2^64 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
          secSum 1023 63 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 7104 F gs H1 Rf A1
            B1 M T D1 P2 C1 P0))) ≤
      2^64 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            secSum 1023 63 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
              (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 7104 F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + t1) *
              (secondSize 1023 63 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e *
                secCount 1023 63 p))) := by
  have h := spare_two_share (s := 1023) (w := 63) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB t2
    R 3 hR3 p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res 8 7104 192 pilot3_roll_fit F hF gs 8 1
    len (gamma_one 63 192 (by decide)) M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1 B0 B1 a0 a1
    bb0 bb1 C0 C1 b0 b1 (2^64) 1 (by decide) hk
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq, Nat.one_mul] at h
  exact h

/-- The same as `pilot3_spare_all`, for `IC-PILOT-5`: tags, masks and confirmation strings of
128 bits each, a receipt of 512 bits; the fraction of tickets is the same, at most `2^-64`. The
fractions differ by at most `(60r + 10q + 19r₂ + 3q₂ + 1) / 2^128 + t1 / 2^64` in both
directions. The second summand is determined by the fraction of tickets, not by the tag length;
it is larger than the first as soon as there is at least one spare block, while
`60r + 10q + 19r₂ + 3q₂ + 1` is smaller than `2^64`. -/
theorem pilot5_spare_all (codesA0 codesA1 : List (BitVec (8 * (1023+1))))
    (hlenA : codesA0.length = codesA1.length) (t1 : Nat)
    (codesB0 codesB1 : List (BitVec (8 * (1023+1)))) (hlenB : codesB0.length = codesB1.length)
    (t2 : Nat) (R : Nat) (hR3 : 3 ≤ R) (p : Nat) (hw : p + 2 * R ≤ 2^(8 * (1023+1)))
    (tk : Nat → Bool) (ctl : BitVec (8 * (1023+1)) → Bool) (hz : ctl 0 = false)
    (hk : ticketCount ctl * 2^64 ≤ 2^(8 * (1023+1)))
    (link0 : ∀ j x, codesA0[j]? = some x → ctl x = tk j)
    (link1 : ∀ j x, codesA1[j]? = some x → ctl x = tk j)
    (tkIn : ∀ j, tk j = true → j < codesA1.length)
    {e r q : Nat} (hr : r ≤ R) (P0 : VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m e r q)
    (inc : P0.Incomplete) (sk : SkipsFrom (codesA1.length + t1) P0) (res : Reserved R P0)
    (F : Log 1023 127 m → List Bool → List Bool) (hF : ∀ ℓ x, (F ℓ x).length = 512)
    (gs : Log 1023 127 m → List (List Bool)) (len : ∀ ℓ, (gs ℓ).length ≤ 8)
    (M : Nat) (T : Log 1023 127 m → List Bool → Log 1023 127 m2 → Bool)
    (D0 D1 : Log 1023 127 m → List Bool → List Bool →
      Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m2)
    {e2 r2 q2 : Nat}
    (P2 : Log 1023 127 m → List Bool → VPlan (8 * (1023+1)) (127+1) (127+1) (127+1) m2 e2 r2 q2)
    (inc2 : ∀ ℓ z, (P2 ℓ z).Incomplete) (d0 : ∀ ℓ z kd, Bounded M (D0 ℓ z kd))
    (d1 : ∀ ℓ z kd, Bounded M (D1 ℓ z kd))
    (H0 H1 : Log 1023 127 m → List (BitVec (8 * (1023+1))) → Nat)
    (h0 : ∀ ℓ ys, H0 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (h1 : ∀ ℓ ys, H1 ℓ ys ≤ secondSize 1023 127 m2 M e2)
    (Rf : Log 1023 127 m → Nat) (hR : ∀ ℓ, Rf ℓ ≤ secondSize 1023 127 m2 M e2)
    (A0 A1 B0 B1 : List Bool → LeafPay (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (a0 : ∀ kd e' sy air lost g st hist, A0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (a1 : ∀ kd e' sy air lost g st hist, A1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb0 : ∀ kd e' sy air lost g st hist, B0 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (bb1 : ∀ kd e' sy air lost g st hist, B1 kd e' sy air lost g st hist ≤
      secondSize 1023 127 m2 M e2 *
        (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1) m)^e')
    (C0 C1 : List Bool → Nat → Cont (List Bool) (8 * (1023+1)) (127+1) (127+1) (127+1) m)
    (b0 : ∀ kd i, Bounded 1 (C0 kd i)) (b1 : ∀ kd i, Bounded 1 (C1 kd i)) :
    2^128 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
        (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
          secSum 1023 127 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
            (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 5888 F gs H0 Rf A0 B0 M T D0 P2 C0
            P0))) ≤
      2^128 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun xs =>
          cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
            secSum 1023 127 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 5888 F gs H1 Rf A1
              B1 M T D1 P2 C1 P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 2^64 * t1) *
              (secondSize 1023 127 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                    m)^e *
                secCount 1023 127 p))) ∧
    2^128 * cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) (fun xs =>
        cellsSum (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) (fun ys =>
          secSum 1023 127 p (twoGame codesA1 codesB1 xs ys R 3 p tk ctl 8 5888 F gs H1 Rf A1
            B1 M T D1 P2 C1 P0))) ≤
      2^128 * (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            secSum 1023 127 p (twoGame codesA0 codesB0 (zeros (8 * (1023+1)) t1)
              (zeros (8 * (1023+1)) t2) R 3 p tk ctl 8 5888 F gs H0 Rf A0 B0 M T D0 P2 C0
              P0))) +
        cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t1 0) *
          (cellsSize (fun _ : Nat => words (8 * (1023+1))) (List.replicate t2 0) *
            ((60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 + 2^64 * t1) *
              (secondSize 1023 127 m2 M e2 *
                  (veilSize (((8 * (1023+1) + (127+1)) + (127+1)) + ((127+1) + (127+1))) (127+1)
                    m)^e *
                secCount 1023 127 p))) := by
  have h := spare_two_share (s := 1023) (w := 127) codesA0 codesA1 hlenA t1 codesB0 codesB1 hlenB
    t2 R 3 hR3 p hw tk ctl hz link0 link1 tkIn hr P0 inc sk res 8 5888 512 pilot5_roll_fit F hF gs
    8 1 len (gamma_one 127 512 (by decide)) M T D0 D1 P2 inc2 d0 d1 H0 H1 h0 h1 Rf hR A0 A1 B0 B1
    a0 a1 bb0 bb1 C0 C1 b0 b1 (2^64) (2^64) (by decide) hk
  have eq : 2 * (19 * r + 3 * q) + ((19 * r2 + 3 * q2) + 1) + 2 * (5 * r + q) +
      2 * (6 * r + q) = 60 * r + 10 * q + 19 * r2 + 3 * q2 + 1 := by omega
  rw [eq] at h
  exact h

end ProfilesAll
/-! ## Check of the definitions on small parameters -/

section Small

/-- The tickets of the example: blocks of two bits with the top bit 1. -/
def ctl2 : BitVec 2 → Bool := fun x => x.getMsbD 0

/-- The definitions are not empty. The blocks of two bits that are not tickets are 0 and 1. There
are 4 tuples of two such blocks and 16 tuples of two arbitrary blocks. The zero block is not a
ticket, block 2 is a ticket. Three zero spare blocks are a list of length 3. Only values are
proved. -/
theorem spare_counts :
    plain ctl2 = [0#2, 1#2] ∧
      cellsSize (fun _ : Nat => plain ctl2) (List.replicate 2 0) = 4 ∧
      cellsSize (fun _ : Nat => words 2) (List.replicate 2 0) = 16 ∧
      ctl2 0 = false ∧ ctl2 2#2 = true ∧
      (zeros 2 3).length = 3 := by
  decide

/-- The tuple `[1, 0]` is drawn from the list of blocks that are not tickets, one for each of two
indices. -/
theorem spare_drawn : Drawn (fun _ : Nat => plain ctl2) [1#2, 0#2] (List.replicate 2 0) :=
  ⟨by decide, by decide, trivial⟩

/-- An example on the boundary of the condition "there are no tickets among the values of the
spare blocks". If the ticket block 2 is appended to an empty stream without control places, the
premise of the constructor `Rollover.Sessions.roll` on the consistency of the marks with the
blocks of the stream does not hold: the block at place 0 is a ticket, and there is no mark
there. This shows that the condition is needed to derive the premise, and does not refute the
bound. -/
theorem spare_ticket :
    ¬ ∀ (j : Nat) (x : BitVec 2),
      ([] ++ [2#2] : List (BitVec 2))[j]? = some x → ctl2 x = false :=
  fun h => absurd (h 0 2#2 rfl) (by decide)

/-- The definition `SpareChain` is not empty: the conditions of its constructors are satisfiable
for three sessions with the parameters of `IC-PILOT-3` on three routes (three named pieces,
eight masks of the next session, a receipt mask of 192 bits, at most eight guesses), with one
spare block in each session. The streams without spare blocks are empty, there are no tickets,
the strategies have no steps, so no rollover and no supply happens in the example: it shows only
that the definition has elements, that the bounds add up, and that a valid tuple of values
exists. The numerator of the bound here is 2: one unit of `γ` for each of the two sessions with
a rollover. -/
theorem spare_three : ∃ (Γ0 : FromSecret 63) (Γ1 : Spares 1023 → FromSecret 63)
    (V : Spares 1023 → Prop) (N β : Nat),
    SpareChain 1023 63 3 2 8 Γ0 Γ1 V N β ∧ β = 2 ∧ V [[0], [0], [0]] := by
  have nb : ∀ M : Nat, Bounded M
      (noCont (K := List Bool) (d := 8 * (1023+1)) (v := 63+1) (w := 63+1) (c := 63+1)
        (m := 2)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _
  have hw : 8 + 2 * 3 ≤ 2^(8 * (1023+1)) := pow_room 1023
  have lastS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    SpareChain.last (s := 1023) (w := 63) (m := 2) [] [] rfl 1 8
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial (fun _ => true) 1
      (fun _ => noCont) (fun _ => noCont) (fun _ => nb 1) (fun _ => nb 1)
  have midS := fun (_ : Log 1023 63 2) (_ : List Bool) =>
    SpareChain.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ _
      lastS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1)
  exact ⟨_, _, _, _, _,
    SpareChain.roll (s := 1023) (w := 63) (m := 2) [] [] rfl 1 3 3 (Nat.le_refl 3) 8 hw
      (fun _ => false) (fun _ => false) rfl (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h) (fun _ h => Bool.noConfusion h) (Nat.zero_le 3)
      (.done : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) 2 0 0 0) trivial
      (fun _ _ => trivial) trivial 8 7104 192 pilot3_roll_fit
      (fun _ _ => List.replicate 192 false) (fun _ _ => List.length_replicate)
      (fun _ => []) 8 1 (fun _ => Nat.zero_le 8) (gamma_one 63 192 (by decide)) _ _ _ _ _
      midS
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ _ _ _ => Nat.zero_le _)
      (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) (fun _ _ => noCont) (fun _ _ => noCont)
      (fun _ _ => nb 1) (fun _ _ => nb 1),
    rfl, ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩⟩

end Small

/-! ## Tickets with given bits; check on small parameters -/

section Head

/-- The feature "the top `g` bits of the block equal `c`". The block has `g + v` bits. -/
def headIs {g v : Nat} (c : BitVec g) : BitVec (g + v) → Bool := fun x => outOf x == c

/-- There are exactly `2^v` blocks with the given top `g` bits out of `2^(g + v)`. -/
theorem head_count {g v : Nat} (c : BitVec g) : ticketCount (headIs (v := v) c) = 2^v := by
  unfold ticketCount
  rw [filter_mass, KeyGrowth.mass_split]
  have e : ∀ o : BitVec g, mass (words v)
      (fun q => if headIs c (KeyGrowth.joinKey o q) = true then 1 else 0) =
      (if o = c then 2^v else 0) := fun o => by
    have hh : ∀ q : BitVec v, headIs c (KeyGrowth.joinKey o q) = (o == c) := fun q => by
      show (outOf (KeyGrowth.joinKey o q) == c) = (o == c)
      rw [KeyGrowth.outOf_joinKey]
    rw [mass_congr _ (fun q => by rw [hh q])]
    by_cases h : o = c
    · subst h
      simp [mass_const]
    · simp [h, mass_const]
  rw [mass_congr _ e]
  exact mass_pick c (fun _ => 2^v)

/-- The fraction of such blocks is `2^-g`: their number multiplied by `2^g` equals the number of
all blocks. -/
theorem head_share {g v : Nat} (c : BitVec g) :
    ticketCount (headIs (v := v) c) * 2^g = 2^(g + v) := by
  rw [head_count, Nat.pow_add, Nat.mul_comm]

/-- The zero block has no nonzero given bits. -/
theorem head_zero {g v : Nat} (c : BitVec g) (hc : c ≠ 0) : headIs (v := v) c 0 = false := by
  have z : outOf (0 : BitVec (g + v)) = 0 := by
    have j : (0 : BitVec (g + v)) = KeyGrowth.joinKey (0 : BitVec g) (0 : BitVec v) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [KeyGrowth.joinKey]
    rw [j, KeyGrowth.outOf_joinKey]
  show (outOf (0 : BitVec (g + v)) == c) = false
  rw [z]
  exact beq_eq_false_iff_ne.mpr (fun h => hc h.symm)

/-- For any block length `n = g + v` there is a feature that does not mark the zero block and
marks exactly `2^-g` of all blocks. -/
theorem head_any {g v : Nat} (c : BitVec g) (hc : c ≠ 0) (n : Nat) (h : n = g + v) :
    ∃ ctl : BitVec n → Bool, ctl 0 = false ∧ ticketCount ctl * 2^g = 2^n := by
  subst h
  exact ⟨headIs c, head_zero c hc, head_share c⟩

/-- The condition of the profiles on the fraction of tickets is satisfiable, and with equality.
For a block of 1024 bytes the feature "the top 64 bits are the number 1: sixty-three zeros and a
one" does not mark the zero block and marks exactly `2^-64` of all blocks. By `head_any` the
same holds for any given 64 bits that are not zero. -/
theorem head_profile :
    ∃ ctl : BitVec (8 * (1023+1)) → Bool, ctl 0 = false ∧
      ticketCount ctl * 2^64 = 2^(8 * (1023+1)) :=
  head_any (g := 64) (v := 8128) 1 (by decide) (8 * (1023+1)) (by decide)

end Head

section SmallAll

/-- Small parameters. Blocks of two bits, tickets are the blocks with the top bit 1: 2 tickets out
of 4, the fraction `1/2`. There are 16 tuples of two blocks, 4 of them without a ticket. -/
theorem taint_counts :
    ticketCount ctl2 = 2 ∧ (words 2).length = 4 ∧ ticketCount ctl2 * 2^1 = 2^2 ∧
      cellsSize (fun _ : Nat => words 2) (List.replicate 2 0) = 16 ∧
      cellsSize (fun _ : Nat => plain ctl2) (List.replicate 2 0) = 4 := by
  decide

/-- The bound of `cells_taint` is attained: one place, the summand 1 on a tuple with a ticket and
0 on the others, `B = 1`. Both sides are equal to 8. -/
theorem taint_tight :
    (words 2).length * cellsSum (fun _ : Nat => words 2) (List.replicate 1 0)
        (fun xs => if xs.any ctl2 then 1 else 0) =
      (words 2).length * cellsSum (fun _ : Nat => plain ctl2) (List.replicate 1 0)
          (fun xs => if xs.any ctl2 then 1 else 0) +
        1 * (ticketCount ctl2 *
          (cellsSize (fun _ : Nat => words 2) (List.replicate 1 0) * 1)) := by
  decide

/-- An example on the boundary of the condition "the summand is at most `B`". If the summand on a
tuple with a ticket is 3 and `B = 1`, the inequality of `cells_taint` is false: 24 on the left,
8 on the right. -/
theorem taint_unbounded :
    ¬ ((words 2).length * cellsSum (fun _ : Nat => words 2) (List.replicate 1 0)
        (fun xs => if xs.any ctl2 then 3 else 0) ≤
      (words 2).length * cellsSum (fun _ : Nat => plain ctl2) (List.replicate 1 0)
          (fun xs => if xs.any ctl2 then 3 else 0) +
        1 * (ticketCount ctl2 *
          (cellsSize (fun _ : Nat => words 2) (List.replicate 1 0) * 1))) := by
  decide

end SmallAll

end Spare
end Retry
