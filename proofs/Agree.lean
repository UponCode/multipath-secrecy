import Supply

set_option autoImplicit false

/-!
# The two parties' copies of a piece agree (stage M36)

A piece of the data key exists at both parties: the sender's copy appears when it has received
the confirmation, the receiver's copy when it has accepted the attempt. In the game
`Veil.veilX` it is Alice who sends under every piece, so the sender here is always her. From these
copies the parties seal and open blocks and cut keys for another cipher and the secret of
the next session. The question: can the two copies of one piece turn out different?

They can, if the adversary modified the attempt in flight and the receiver accepted it anyway.
Here we bound the fraction of variants of the game `Veil.veilX` in which, at the end of the game,
some piece has both copies and they differ.

## What is proved

* `ideal_whole` — in the comparison world of the session of `Retry.lean` both parties get the
  same output of the attempt, and the receiver does not accept the adversary's own sending; no
  divergence arises there in any variant.
* `retry_agree` — hence in the real world it arises no more often than the allowance of the
  theorem `Retry.retry_upper`: `4r · (1 / 2^(d+v+c+2w) + share / keys.length)`.
* `await_agree_sum`, `await_agree_bound`, `veil_agree_bound` — the same estimate for the games
  `Await` and `Veil`, with an additive term `q / 2^c` for early answers. This is the path of
  `Conceal.veil_bad_bound`, followed for another verdict; the lemmas of the chain are generic in
  the verdict.
* `veil_agree_fraction`, `toeplitz_agree`, `pilot3_agree` — the estimate in fractions; for the
  Toeplitz profile with equal tag lengths `(5r + q) / 2^(w+1)`, for `IC-PILOT-3`
  `(5r + q) / 2^64`.
* `split_counts` — the definitions are nonempty; an example in which the round hash is not
  universal and the divergence is reached in all variants.

## What is not here

* Statements about a piece that one of the parties does not have: it is not accepted by the
  receiver, not confirmed to the sender, or already used. The adversary can arrange that only one
  party has the key; this is a denial of service, not a divergence.
* An adversary's own sending accepted by the receiver. It is not part of the event: the game stops
  on it, the verdict is passed on the state at that moment, and a key that the receiver would
  take from such an own sending does not become a piece. The fraction of such variants is bounded
  separately (`Conceal.veil_bad_bound`).
* The numbers `r` and `q` are bounds of the strategy in the model: `r` counts deliveries of
  attempts and adversary's own sendings, `q` counts early answers.
* Games with a continuation after a stop. The verdict reads the state of the game, not the
  log, so the theorems of `Carry.lean` about checks by the log do not apply to it. The game
  here is a stopped one: a matching early answer is counted as an event; after an adversary's
  own sending accepted by the receiver the verdict is passed on the state at that moment.
* A divergence in the middle of the game that had disappeared by the end because the copy was
  used up. For a moment that the strategy can name itself, a node of its tree, the statement is
  obtained for a strategy that stops at that node. There is no statement "there was no
  divergence at any moment of the game" here.
* Conditions on the data tag hash and on the stream: they are arbitrary. Exact XOR-universality
  is required of the round hash; its key is uniform and unknown to the adversary.
* Everything named as absent from `Veil.lean`: the set of readable channels is named when the
  attempt is sent and is at most `m` of `m + 1`, an attempt is delivered in one step, and `r`
  and `q` are bounds of the strategy in the model.

The estimates refer to the model, not to the code of the bench.
-/

namespace Retry
namespace Agree

open WC (Tape tapes words mass tag)
open Counting
open AuthRound
open Multipath (combine split observe tapped)
open KeyGrowth (View roundSize outOf padOf)
open KeyUse (Packet sealPacket openPacket verify)
open Confirm.Loss (Cell sendCell checkCell modifyAt getAt cellsSum cellsSize cellsSum_congr
  cellsSum_const)
open Retry.Data
open Retry.Resume (Sys Memo Slot Hold Ev APlan look step init memoFind gives holdsA aliceSends
  play sim sim_incomplete)
open Retry.Defer (DExp settle flyX flySum noFlights defer_exact flySum_exact Flights Flight
  takeA takeFly fsum fsum_congr fsum_const)
open Retry.Publish
open Retry.Fidelity (Watch Common)
open Retry.LateAck (quiet without)
open Retry.Probe
open Retry.Await (TPlan mayStart inAir awaits confTest flyT lowerT lowered game qSum settle_flyT
  good_init rare_flyT lowerT_incomplete onHist Shape shapeFind cells_affine)
open Retry.Veil
open Retry.Conceal
open Retry.Carry
open Retry.Supply (mass_zero)

/-! ## The verdict "the copies of a piece have diverged" -/

section Verdict

variable {d v w c m : Nat}

/-- A piece has both copies, the sender's and the receiver's, and they differ. -/
def splitCell (cell : Cell d v) : Bool :=
  match cell.snd, cell.rcv with
  | some a, some b => a != b
  | _, _ => false

/-- The verdict "some piece has both copies in place and they differ". -/
def splitV (s : State d v w c m) : Bool := s.cells.any splitCell

/-- The same verdict for games with the receiver's history; it does not read the history. -/
def splitH : State d v w c m → List (BitVec d) → Bool := fun st _ => splitV st

/-- No piece has diverging copies. -/
def Whole (s : State d v w c m) : Prop := ∀ cell ∈ s.cells, splitCell cell = false

theorem any_false {α : Type} (p : α → Bool) : ∀ l : List α, (∀ x ∈ l, p x = false) →
    l.any p = false
  | [], _ => rfl
  | a :: l, h => by
    show (p a || l.any p) = false
    rw [h a (List.mem_cons_self), any_false p l (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rfl

theorem whole_false (s : State d v w c m) (hs : Whole s) : splitV s = false :=
  any_false splitCell s.cells hs

theorem whole_start : Whole (State.start : State d v w c m) :=
  fun _ hc => nomatch hc

/-- A step over one piece preserves the property of all pieces if it preserves it for one. -/
theorem modify_keeps {β : Type} (f : Cell d v → β × Cell d v) (dflt : β)
    (hf : ∀ cell, splitCell cell = false → splitCell (f cell).2 = false) :
    ∀ (n : Nat) (l : List (Cell d v)), (∀ cell ∈ l, splitCell cell = false) →
      ∀ cell ∈ (modifyAt f dflt n l).2, splitCell cell = false
  | 0, [], _, cell, hc => by
    have e : cell ∈ ([] : List (Cell d v)) := hc
    exact nomatch e
  | _+1, [], _, cell, hc => by
    have e : cell ∈ ([] : List (Cell d v)) := hc
    exact nomatch e
  | 0, a :: as, h, cell, hc => by
    rcases List.mem_cons.mp hc with e | e
    · rw [e]
      exact hf a (h a List.mem_cons_self)
    · exact h cell (List.mem_cons_of_mem a e)
  | n+1, a :: as, h, cell, hc => by
    rcases List.mem_cons.mp hc with e | e
    · rw [e]
      exact h a List.mem_cons_self
    · exact modify_keeps f dflt hf n as (fun x hx => h x (List.mem_cons_of_mem a hx)) cell e

theorem send_keeps (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v)
    (hc : splitCell cell = false) : splitCell (sendCell h x cell).2 = false := by
  rcases cell with ⟨snd, rcv, msg⟩
  cases snd with
  | none => exact hc
  | some s => rfl

theorem check_keeps (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v)
    (hc : splitCell cell = false) : splitCell (checkCell h p cell).2 = false := by
  rcases cell with ⟨snd, rcv, msg⟩
  cases rcv with
  | none => exact hc
  | some k => cases snd <;> rfl

theorem whole_send (h : BitVec d → BitVec v) (n : Nat) (x : BitVec d) (s : State d v w c m)
    (hs : Whole s) : Whole (stepSend h n x s).2 :=
  modify_keeps (sendCell h x) (0, 0) (send_keeps h x) n s.cells hs

theorem whole_check (h : BitVec d → BitVec v) (n : Nat) (p : Packet d v) (s : State d v w c m)
    (hs : Whole s) : Whole (stepCheck h n p s).2 :=
  modify_keeps (checkCell h p) (false, false) (check_keeps h p) n s.cells hs

/-- A piece whose two copies are taken from the same value does not diverge. -/
theorem newChunk_whole (toB ack acc : Bool) (ca : BitVec (d + v)) :
    splitCell (newChunk toB ack acc ca ca) = false := by
  cases toB <;> cases ack <;> cases acc <;> simp [newChunk, splitCell]

theorem whole_grow (dir : Nat → Bool) (i : Nat) (s : State d v w c m) (t : Tried d v w c m)
    (ca : BitVec (d + v)) (hs : Whole s) : Whole (s.grow dir i t ca ca) := by
  intro cell hc
  rcases List.mem_append.mp hc with e | e
  · exact hs cell e
  · rw [List.mem_singleton.mp e]
    exact newChunk_whole _ _ _ ca

end Verdict

/-! ## In the comparison world the copies do not diverge -/

section Ideal

variable {K : Type} {d v w c m : Nat}

/-- In the comparison world of the session of `Retry.lean` both parties get the same output of
the attempt, and Bob does not accept the adversary's own sending. Hence from a state without
divergences the game does not arrive at a state with a divergence in any variant: the count of
the verdict `splitV` is zero. -/
theorem ideal_whole (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) :
    ∀ {r : Nat} (plan : Plan d v w c m r) (s : State d v w c m), Whole s →
      ∀ (k : K) (pool : List (MCell w)),
        idealX hash (compile h dir splitV s plan) k pool = 0 := by
  intro r plan
  induction plan with
  | @done r =>
    intro s hs k pool
    show (if splitV s then 1 else 0) * _ = 0
    rw [whole_false s hs]
    exact Nat.zero_mul _
  | send n x next ih =>
    intro s hs k pool
    rw [compile]
    exact ih _ _ (whole_send h n x s hs) k pool
  | deliver n p next ih =>
    intro s hs k pool
    rw [compile]
    exact ih _ _ (whole_check h n p s hs) k pool
  | @attempt r i attack echo next idle ihNext ihIdle =>
    intro s hs k pool
    show tryRound
        (afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
          idealX hash (compile h dir splitV
            (s.grow dir i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
            (next vw (replyOf vw b) (ackOf echo vw a b))) k ps))
        (fun rest => roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
          idealX hash (compile h dir splitV s idle) k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 = 0
    generalize modifyAt takeRound (none, none) i pool = cp
    obtain ⟨⟨oa, ob⟩, rest⟩ := cp
    cases oa with
    | none =>
      show roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
        idealX hash (compile h dir splitV s idle) k rest = 0
      rw [ihIdle s hs k rest]
      rfl
    | some a =>
      show mass (words (((d + v) + c) + (w + w))) (fun key =>
        mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
          afterI (fun vw a b => ackOf echo vw a b) (fun vw a b ps =>
            idealX hash (compile h dir splitV
              (s.grow dir i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
              (next vw (replyOf vw b) (ackOf echo vw a b))) k ps) rest
            (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks))) = 0
      refine (mass_congr _ (fun key => ?_)).trans (mass_zero _)
      refine (mass_congr _ (fun masks => ?_)).trans (mass_zero _)
      generalize tryView hash attack k a ob key masks = vw
      generalize theirKey hash attack k a ob key masks = their
      show mass (words ((d + v) + c)) (fun u =>
        idealX hash (compile h dir splitV
          (s.grow dir i ⟨vw, replyOf vw u, ackOf echo vw u u⟩ (chunkOf u) (chunkOf u))
          (next vw (replyOf vw u) (ackOf echo vw u u))) k
          (grown rest (ackOf echo vw u u) vw.2.2 key their)) = 0
      exact (mass_congr _ (fun u =>
        ihNext _ _ _ _ (whole_grow dir i s _ (chunkOf u) hs) k _)).trans (mass_zero _)
  | solo i key tg next ih =>
    intro s hs k pool
    show roundSize (((d + v) + c) + (w + w)) m * 2^((d + v) + c) *
      idealX hash (compile h dir splitV s next) k (modifyAt takeSolo none i pool).2 = 0
    rw [ih s hs k _]
    rfl

/-- Divergence of the copies in a session with round rejections. The count of variants of the real
world in which the game ends in a state with a divergence is at most the allowance of the
theorem `Retry.retry_upper`: in fractions `4r · (1 / 2^(d+v+c+2w) + share / keys.length)`. The
data tag hash is arbitrary. -/
theorem retry_agree {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (S : List MSym) {r : Nat}
    (plan : Plan d v w c m r) (incomplete : plan.Incomplete) :
    (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        realSum keys hash S (compile h dir splitV State.start plan) ≤
      cellsSize (mconc w) S * slack keys share ((d + v) + c) w m r := by
  have up := retry_upper xu S (compile h dir splitV State.start plan)
    (compile_incomplete h dir splitV plan State.start incomplete)
  have zero : idealSum keys hash S (compile h dir splitV State.start plan) = 0 := by
    unfold idealSum
    refine (mass_congr _ (fun k => ?_)).trans (mass_zero _)
    refine (cellsSum_congr _ _ (fun pool =>
      ideal_whole hash h dir plan State.start whole_start k pool)).trans ?_
    rw [cellsSum_const]
    rfl
  rw [zero, Nat.mul_zero, Nat.zero_add] at up
  exact up

end Ideal

/-! ## Transfer to the game with reading in flight -/

section Lift

variable {K : Type} {d v w c m : Nat}

/-- Divergence of the copies or a matching early answer in the game `Await`: at most as often as
a divergence in the game `Resume.play` plus `q / 2^c`. This is `Conceal.await_bad_sum` for the
verdict `splitH`. -/
theorem await_agree_sum (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (codes : List (BitVec d)) (p : Nat) {e r q : Nat} (P : TPlan d v w c m e r q) :
    2^c * qSum keys hash (start p) (game h codes splitH p P) ≤
      2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
        realSum keys hash (start p) (compile h toBob splitV State.start
          (play toBob p (lowered codes p P)))) +
        keys.length * (cellsSize (mconc w) (start p) *
          (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))) := by
  have settled : settle (mute (game h codes splitH p P)) =
      compile h toBob splitV State.start (play toBob p (lowered codes p P)) := by
    have h2 : settle (mute (game h codes splitH p P)) =
        pcompile h splitH State.start [] (play toBob p (lowered codes p P)) :=
      settle_flyT h _ _ P (init p) [] [] [] Watch.start State.start [] (good_init p)
    rw [h2]
    exact pcompile_log h splitV _ State.start []
  unfold qSum realSum
  have each : ∀ k : K, 2^c * cellsSum (mconc w) (start p) (fun pool =>
      flyQ hash (game h codes splitH p P) k pool (noFlights _ _ _)) ≤
      2^c * (roundSize (((d + v) + c) + (w + w)) m)^e *
        cellsSum (mconc w) (start p) (fun pool =>
          realX hash (compile h toBob splitV State.start
            (play toBob p (lowered codes p P))) k pool) +
      cellsSize (mconc w) (start p) *
        (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)) := by
    intro k
    refine cells_affine _ _ _ _ _ _ _ (fun pool => ?_)
    rw [Nat.mul_assoc, ← settled]
    exact probe_bound hash c (game h codes splitH p P) (rare_flyT h _ _ P _ _ _ _ _ _ _) k pool
  have all := mass_affine keys _ _ _ _ _ each
  rw [Nat.mul_assoc] at all
  exact all

/-- Divergence of the copies or a matching early answer in the game `Await`, the estimate as a
count. -/
theorem await_agree_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : TPlan d v w c m e r q) (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        qSum keys hash (start p) (game h codes splitH p P)) ≤
      2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
          (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)) +
        (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
          (keys.length * (cellsSize (mconc w) (start p) *
            (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r)))) := by
  have summed := await_agree_sum keys hash h codes p P
  rw [← Nat.mul_assoc] at summed
  have old := retry_agree xu h toBob (start p) (play toBob p (lowered codes p P))
    (sim_incomplete toBob _ _ _ (lowerT_incomplete _ P _ _ _ _ incomplete))
  exact Retry.Await.combine _ _ _ _ _ _ _ summed old

/-- Divergence of the copies or a matching early answer in the game with reading in flight, the
estimate as a count. The normalization is as in `Conceal.veil_bad_bound`; the term for data
forgery is absent here, and nothing is required of the data tag hash. -/
theorem veil_agree_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (incomplete : P.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        ((2^w * roundSize (((d + v) + c) + (w + w)) m)^e *
          (roundSize (((d + v) + c) + (w + w)) m)^r *
          veilSum keys hash h codes splitH p P)) ≤
      ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e *
        (2^c * ((roundSize (((d + v) + c) + (w + w)) m)^e *
            (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r)) +
          (keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
            (keys.length * (cellsSize (mconc w) (start p) *
              (q * (roundSize (((d + v) + c) + (w + w)) m)^(e + r))))) := by
  have summed := mass_mono (tapes (advs (((d + v) + c) + (w + w)) w m) e)
    (fun αs => await_agree_bound xu h codes p (lift (fun _ => none) αs P)
      (lift_incomplete P _ αs tabOk_none incomplete))
  rw [mass_const, WC.tapes_length, advs_length, mass_scale_left, mass_scale_left,
    veil_sum_exact keys hash h codes splitH (fun _ _ => rfl) p P incomplete] at summed
  exact summed

end Lift

/-! ## The estimate in fractions -/

section Fraction

/-- Closed-form arithmetic of the divergence estimate. -/
theorem agree_arith (Ne Ve We WRe Re Rr c2 D1r Gr kl cs sl q r D1 ks vl Rer : Nat)
    (hN : Ne = Ve * We) (hC : WRe = We * Re)
    (hs : sl * D1 = 4 * (r * (ks * (D1r * (kl * vl))))) (hv : vl = Rr * Gr)
    (hR : Rer = Re * Rr) :
    Ne * (c2 * (Re * (cs * sl)) + D1r * Gr * (kl * (cs * (q * Rer)))) * (D1 * c2) =
      (4 * r * ks * c2 + q * D1) * (c2 * (D1r * Gr * (WRe * Rr)) * (kl * (cs * Ve))) := by
  subst hN hC hv hR
  have a1 : Ve * We * (c2 * (Re * (cs * sl))) * (D1 * c2) =
      Ve * We * c2 * Re * cs * c2 * (sl * D1) := by ac_rfl
  have a2 : Ve * We * c2 * Re * cs * c2 * (4 * (r * (ks * (D1r * (kl * (Rr * Gr)))))) =
      4 * r * ks * c2 * (c2 * (D1r * Gr * (We * Re * Rr)) * (kl * (cs * Ve))) := by ac_rfl
  have a3 : Ve * We * (D1r * Gr * (kl * (cs * (q * (Re * Rr))))) * (D1 * c2) =
      q * D1 * (c2 * (D1r * Gr * (We * Re * Rr)) * (kl * (cs * Ve))) := by ac_rfl
  rw [dist2, a1, hs, a2, a3, Nat.add_mul]

/-- Profile arithmetic: for `4 · W ≤ T` the coefficient is at most `(5r + q)` times the common
factor, and the factor cancels. -/
theorem frac5 (S W T kl c2 share r q X Tot : Nat) (hk : kl = S * W) (hc : W = c2)
    (hsh : S = share) (hT : 4 * W ≤ T) (pos : 0 < S * W * T)
    (h : kl * T * c2 * X ≤ (4 * r * (kl + T * share) * c2 + q * (kl * T)) * Tot) :
    c2 * X ≤ (5 * r + q) * Tot := by
  subst hk hc hsh
  have small : r * (S * W) * (4 * W) ≤ r * (S * W) * T := Nat.mul_le_mul_left _ hT
  have s1 : r * (S * W) * (4 * W) = 4 * (r * (S * W * W)) := by ac_rfl
  have s2 : r * (S * W) * T = r * (S * W * T) := by ac_rfl
  have c1 : 4 * r * (S * W + T * S) * W = 4 * (r * (S * W * W)) + 4 * (r * (S * W * T)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have c2' : (5 * r + q) * (S * W * T) = 5 * (r * (S * W * T)) + q * (S * W * T) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have coef : 4 * r * (S * W + T * S) * W + q * (S * W * T) ≤ (5 * r + q) * (S * W * T) := by
    rw [c1, c2']
    rw [s1, s2] at small
    omega
  have h2 := Nat.le_trans h (Nat.mul_le_mul_right Tot coef)
  have e0 : S * W * T * W * X = S * W * T * (W * X) := by ac_rfl
  have e2 : (5 * r + q) * (S * W * T) * Tot = S * W * T * ((5 * r + q) * Tot) := by ac_rfl
  rw [e0, e2] at h2
  exact Nat.le_of_mul_le_mul_left h2 pos

variable {K : Type} {d v w c m : Nat}

/-- Divergence of the copies in the game with reading in flight, in fractions. The count of
variants in which the game `Veil.veilX` ends in a state with a divergence or an early answer
matched, multiplied by `keys.length · 2^L · 2^c`, is at most `(4r · (keys.length + 2^L · share) ·
2^c + q · keys.length · 2^L)` times the number of all variants
`keys.length · cellsSize · veilSize^e` (`Veil.veil_total_sum`). That is, the fraction of such
variants is at most `4r · (1 / 2^L + share / keys.length) + q / 2^c`, `L = d+v+c+2w`. Conditions:
the round hash is an exact XOR-universal family, its key is uniform and unknown to the
adversary; there are `p` common masks at the start; in each sending the strategy reads at most
`m` channels out of `m + 1`. The data tag hash and the stream are arbitrary. -/
theorem veil_agree_fraction {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (codes : List (BitVec d)) (p : Nat) {e r q : Nat}
    (P : VPlan d v w c m e r q) (inc : P.Incomplete) :
    keys.length * 2^(((d + v) + c) + (w + w)) * 2^c * veilSum keys hash h codes splitH p P ≤
      (4 * r * (keys.length + 2^(((d + v) + c) + (w + w)) * share) * 2^c +
          q * (keys.length * 2^(((d + v) + c) + (w + w)))) *
        (keys.length * (cellsSize (mconc w) (start p) *
          (veilSize (((d + v) + c) + (w + w)) w m)^e)) := by
  cases keys with
  | nil =>
    show 0 * 2^(((d + v) + c) + (w + w)) * 2^c * _ ≤ _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | cons k0 ks =>
    have hN : ((2^(((d + v) + c) + (w + w)))^(m+1) * (2^w)^(m+1))^e =
        (veilSize (((d + v) + c) + (w + w)) w m)^e * (2^w)^e := by
      rw [guess_size, Nat.mul_pow]
    have closed := agree_arith _ _ _ _ _ _ (2^c) _ _ (k0 :: ks).length
      (cellsSize (mconc w) (start p)) _ q r _ _ _ _ hN (Nat.mul_pow _ _ _)
      (Retry.slack_closed (k0 :: ks) share ((d + v) + c) w m r) (Nat.mul_pow _ _ _)
      (Nat.pow_add _ _ _)
    have bound := veil_agree_bound xu h codes p P inc
    have res := cancel_arith _ _ _ _ 0 _ _ _ _
      (Nat.le_trans bound (Nat.le_add_left _ _)) closed
      (scale_pos _ _ _ _ _ _ _ _ (Nat.succ_pos _))
    rw [Nat.mul_zero, Nat.zero_add] at res
    exact res

variable {s : Nat}

/-- Agreement of the two parties' copies of a piece for the Toeplitz profile with equal tag
lengths. The block has `s + 1` bytes; the data tag, the round tag and the confirmation string
have `w + 1` bits each; the round hash is Toeplitz, its key is uniform and unknown to the
adversary; there are `p` common masks at the start; the attempt tag is split over the channels
together with the key. For any data tag hash `h`, any stream and any strategy that in each
sending reads at most `m` channels out of `m + 1`: the number of variants in which the game
`Veil.veilX` ends in a state where some piece has both copies and they differ, or an early
answer matched Alice's string, multiplied by `2^(w+1)`, is at most `(5r + q)` times the number
of all variants. That is, the fraction of such variants is at most `(5r + q) / 2^(w+1)`.

What this means and what it does not. The sender's copy and the receiver's copy of one piece are
what each party cuts the keys for another cipher and the secret of the next session from;
outside the named event, at the end of the game every piece whose two copies are in place has
them equal. The verdict is passed on the state at the end of the game. A strategy that stops at
a node of its choice gives the same statement for that node; there is no statement about all
moments of the game at once. About a piece that one of the parties does not have (not accepted,
not confirmed or already used) the theorem says nothing. The game is a stopped one: a matching
early answer is counted as an event; an adversary's own sending accepted by Bob is not part of the
event: after it the verdict is passed on the state at that moment, and its fraction is bounded
in `Conceal.veil_bad_bound`. This is an estimate for the model; `r` and `q` are bounds of the
strategy in the model: deliveries of attempts together with adversary's own sendings, and early
answers. -/
theorem toeplitz_agree (h : BitVec (8 * (s+1)) → BitVec (w+1))
    (codes : List (BitVec (8 * (s+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (s+1)) (w+1) (w+1) (w+1) m e r q) (inc : P.Incomplete) :
    2^(w+1) * veilSum (pubKeys s (w+1) w (w+1)) (Toeplitz.hash (w+1)) h codes splitH p P ≤
      (5 * r + q) * ((pubKeys s (w+1) w (w+1)).length *
        (cellsSize (mconc (w+1)) (start p) *
          (veilSize (((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1))) (w+1) m)^e)) :=
  frac5 (2^(pubBits s (w+1) w (w+1))) (2^(w+1))
    (2^(((8 * (s+1) + (w+1)) + (w+1)) + ((w+1) + (w+1)))) _ _ _ r q _ _
    (pubKeys_split s w) rfl rfl
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16)) (wide s w))
    (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    (veil_agree_fraction (Toeplitz.exact_xu (w+1) (pubBits s (w+1) w (w+1))) h codes p P inc)

/-- The form for the profile `IC-PILOT-3`: a block of 1024 bytes, the tags and the confirmation
string of 64 bits each. The fraction of variants in which at the end of the game some piece has
both copies and they differ, or an early answer matched, is at most `(5r + q) / 2^64`. A special
case of `toeplitz_agree` with `s = 1023`, `w = 63`; the number of routes is arbitrary. -/
theorem pilot3_agree {m : Nat} (h : BitVec (8 * (1023+1)) → BitVec (63+1))
    (codes : List (BitVec (8 * (1023+1)))) (p : Nat) {e r q : Nat}
    (P : VPlan (8 * (1023+1)) (63+1) (63+1) (63+1) m e r q) (inc : P.Incomplete) :
    2^64 * veilSum (pubKeys 1023 (63+1) 63 (63+1)) (Toeplitz.hash (63+1)) h codes splitH p P ≤
      (5 * r + q) * ((pubKeys 1023 (63+1) 63 (63+1)).length *
        (cellsSize (mconc (63+1)) (start p) *
          (veilSize (((8 * (1023+1) + (63+1)) + (63+1)) + ((63+1) + (63+1))) (63+1) m)^e)) :=
  toeplitz_agree (s := 1023) (w := 63) h codes p P inc

end Fraction

/-! ## Checking the definitions at small parameters -/

section Small

/-- An honest attempt under mask 0: Bob accepts, Alice receives the confirmation. -/
def fairRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (untouched (((1 + 0) + 1) + (1 + 1)) 1) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The same attempt, but the adversary shifts in flight the high bit of the single packet, the
pad part of the piece. The shift does not touch the confirmation string. -/
def bendRun : VPlan 1 0 1 1 0 1 1 0 :=
  .start 0 (.cons false .nil) (fun _ _ =>
    .land 0 (.cons (.shift 8) .nil) (untouched 1 1) (fun _ rp => rp)
      (fun _ _ => .confirm 0 (fun _ => .done)) .done) .done

/-- The count of the verdict `splitH` with a constant round hash, one hash key, one common mask
and an empty stream. -/
def split0 {e r q : Nat} (P : VPlan 1 0 1 1 0 e r q) : Nat :=
  veilSum [()] (fun (_ : Unit) (_ : BitVec (((1 + 0) + 1) + (1 + 1))) => (0 : BitVec 1))
    (fun _ => (0 : BitVec 0)) [] splitH 1 P

set_option maxRecDepth 100000 in
/-- The definitions are nonempty, and the condition on the round hash is essential for the event
itself. Small parameters: the block and the confirmation string of one bit each, one common mask,
one channel; 32 variants in all. The round hash is constant, that is, not XOR-universal: the
theorem does not apply to the example.

* An honest attempt (`fairRun`): the copies of the piece agree in all variants, count 0.
* A shift of the pad part in flight (`bendRun`): with a constant hash Bob always accepts the
  modified attempt, Alice receives the confirmation, and the copies diverge in all 32 variants.

The example shows that the verdict distinguishes a consistent state from a diverging one and that
without the condition on the round hash a divergence is reachable. It says nothing about the
tightness of the estimate `toeplitz_agree`. -/
theorem split_counts : split0 fairRun = 0 ∧ split0 bendRun = 32 := by
  decide

end Small

end Agree
end Retry
