import Resume

set_option autoImplicit false

/-!
# Device ledger and game: correspondence

`Resume.lean` defines the game with deferred confirmation by a translation `sim` into the game
of `RetryData.lean`. The translation decides what Alice does from the ledger `Sys`; that the
ledger matches what the game actually contains is not proved there. Also not proved there is
that the number in `resume_false_ack_bound` applies to the actual key issue: the event of that
bound is a string match recorded at the attempt. Here the items listed below are proved; what
remains open is named in the last section.

## The game with an observer

`acompile` is the same game written directly, with an observer `Watch`. The verdict in it sees
the device ledger, the observer's records and the game state. If the verdict looks only at the
game state, the experiment tree coincides with `compile ∘ sim` (`acompile_eq`): the observer
does not influence the course of the game. It marks three events.

* `slip` — the ledger diverged from the game's stock of masks: the ledger says the mask is
  spare, but the attempt did not take place in the game; the attempt numbered `deadIx` took
  place; Bob accepted an attempt under a mask that the ledger says he does not have.
* `gap` — Alice issued the key of a piece that she does not have in the game at that moment.
* `wrong` — on delivery of an answer, Alice issued the key of an attempt that Bob rejected.

## What is proved

* `no_slip`, `no_slip_sum`, `boot_no_slip` — starting from a ledger that fits the stock, there
  is no variant with the `slip` mark. From the start of the game (`init p` and a stock of `p`
  shared masks) and after an initial session with a broker.
* `fitS_init`, `fitS_attempt`, `fitS_confirm`, `fitS_restartA`, `fitS_stray` — the invariant
  `FitS` ("the ledger fits the stock") at the start and at every transition: an attempt,
  including one rejected by Bob; an answer, including a delayed one; a restart; an adversary's
  own sending.
* `no_gap`, `no_gap_sum`, `fitD_init`, `fitD_attempt`, `fitD_confirm`, `fitD_send`,
  `fitD_check` — there is no variant with the `gap` mark: a key issue permits work with data
  under a piece that Alice has in the game.
* `wrong_le`, `false_issue_bound` — there are no more variants with the `wrong` mark than
  variants with a string match on a rejected attempt; hence the bound `r / 2^c + 4r · ε` for
  an actual false issue.
* `demoWatch_counts` — examples: the observer is not blind, and key issue and match are
  different events.

## Assumptions

The same as in `Resume.lean`: the answer string is assigned no later than Bob's answer; a
restart occurs between steps; an attempt is atomic. The start is the ledger `init p` and a
stock of `p` shared masks.

## What the types fix, and what is not here

* The observer marks a divergence at Bob's side in one direction only: Bob accepted an attempt
  under a mask that the ledger says he does not have. The converse (the ledger says Bob has
  the mask, the game says he does not) is not visible in the outcomes of the game. It is
  excluded by the invariant `FitS`, which states an equivalence for Bob's masks, but it is not
  expressed by a separate counter.
* For Alice the invariant is one-sided: where the ledger says the mask is spare, it is present
  in the game; where it is consumed, it is not. A mask that Alice of the game has received,
  while the ledger has not yet accepted it or never will, lies idle in the game: that is how
  the translation is built.
* `gap` is checked at the moment of key issue, not at every use of a piece, and only for
  Alice's side. The ledger of Bob's pieces is not reconciled with the pieces of the game by a
  separate theorem: a piece appears in Bob's ledger when he accepted an attempt and the ledger
  said he had the mask; this coincides with acceptance in the game because the third kind of
  divergence does not occur (`no_slip`).
* The correspondence concerns the presence of masks and pieces, not their values.
* No marks are set after an adversary's own sending accepted by Bob: the game ends on it.
* The bound `false_issue_bound` is given for a ready shared secret; it is not carried over to
  the whole work with an initial session.
* Secrecy is not touched here: in `resume_secrecy` the observations are the game log of
  `RetryData.lean`, without the observer's records.
* The devices' memory by names is in `Devices.lean`; here the ledger is kept by places.
-/

namespace Retry
namespace Fidelity

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched Attack)
open KeyGrowth (View outOf padOf roundSize)
open KeyUse (Packet sealPacket verify)
open Confirm.Loss (Cell Obs modifyAt sendCell checkCell cellsSum cellsSize getAt)
open Retry.Data
open Retry.Resume

/-! ## The game with an observer -/

/-- What the observer records during the game. `slip` — the ledger diverged from the game's
stock of masks. `gap` — Alice issued the key of a piece that she does not have in the game.
`wrong` — Alice issued the key of an attempt that Bob rejected. `rej` — indexed by the mask
number of the attempt: whether Bob rejected it. -/
structure Watch where
  slip : Bool
  gap : Bool
  wrong : Bool
  rej : List (Nat × Bool)

/-- Start: nothing has happened, there were no attempts. -/
def Watch.start : Watch := ⟨false, false, false, []⟩

/-- Whether Bob rejected the attempt under mask number `i`; if there was no such attempt,
"no". -/
def rejOf (i : Nat) : List (Nat × Bool) → Bool
  | [] => false
  | (j, b) :: l => if j = i then b else rejOf i l

section Game

variable {d v w c m : Nat}

/-- The side of a piece that belongs to Alice: for `toBob` she is the sender, otherwise the
receiver. -/
def aliceSide (toBob : Bool) (cell : Cell d v) : Option (BitVec (d + v)) :=
  if toBob then cell.snd else cell.rcv

/-- Whether Alice has the piece numbered `n` in the game. -/
def aliceHas (dir : Nat → Bool) (tries : List Nat) (n : Nat) (cells : List (Cell d v)) : Bool :=
  match getAt n tries, getAt n cells with
  | some i, some cell => (aliceSide (dir i) cell).isSome
  | _, _ => false

/-- The observer after an attempt under mask `i` that took place in the game. Divergence: Bob
accepted the attempt although the ledger says he does not have a mask under this number. -/
def Watch.tried (g : Watch) (s : Sys) (i : Nat) (acc : Bool) : Watch :=
  ⟨g.slip || (acc && !bobHas s i), g.gap, g.wrong, (i, !acc) :: g.rej⟩

/-- The observer that has marked a divergence between the ledger and the stock. -/
def Watch.slipped (g : Watch) : Watch := ⟨true, g.gap, g.wrong, g.rej⟩

/-- The observer after an answer with number `i`. If Alice issued a key: `gap` — she does not
have the piece in the game; `wrong` — Bob rejected this attempt. -/
def Watch.answered (g : Watch) (dir : Nat → Bool) (s : Sys) (i : Nat) (ok : Bool)
    (cells : List (Cell d v)) : Watch :=
  ⟨g.slip,
    g.gap || (match issued s (.confirm i ok) with
      | some n => !aliceHas dir s.tries n cells
      | none => false),
    g.wrong || (gives s i ok && rejOf i g.rej), g.rej⟩

/-- The game with deferred confirmation in which the verdict sees not only the game state of
`RetryData.lean` but also the device ledger and the observer's records. The course of the game
is the same as that of `compile ∘ sim`: this is proved by `acompile_eq`. The observer does not
influence the course of the game.

The observer marks a divergence (`slip`) in three cases: the ledger says the mask is spare,
but the attempt did not take place in the game; the attempt numbered `deadIx` took place; Bob
accepted an attempt under a mask that the ledger says he does not have. The marks `gap` and
`wrong` are set at the moment of key issue. -/
def acompile (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (W : Sys → Watch → State d v w c m → Bool) :
    {r : Nat} → Sys → Memo → Watch → State d v w c m → APlan d v w c m r →
      Retry.Exp ((d + v) + c) w m r
  | _, s, _, g, st, .done => .leaf (W s g st)
  | _, s, mm, g, st, .send n x next =>
    if !holdsA s n && aliceSends dir s n then acompile h dir W s mm g st (next (0, 0))
    else acompile h dir W s mm g (stepSend h n x st).2 (next (stepSend h n x st).1)
  | _, s, mm, g, st, .deliver n p next =>
    if !holdsA s n && aliceChecks dir s n then acompile h dir W s mm g st (next false)
    else acompile h dir W s mm g (stepCheck h n p st).2 (next (stepCheck h n p st).1)
  | _, s, mm, g, st, .attempt i attack echo next idle =>
    if look Slot.off i s.alice.masks = .spare then
      .round i attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => acompile h dir W (step s (.attempt i vw.2.2))
          ((i, if (echo vw (replyOf vw b)).isSome then some (ackOf echo vw a b) else none) :: mm)
          (g.tried s i vw.2.2)
          (st.grow dir i ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a) (chunkOf b))
          (next vw (replyOf vw b)))
        (acompile h dir W s mm g.slipped st idle)
    else
      .round (deadIx s.alice.masks) attack (fun vw a b => ackOf echo vw a b)
        (fun vw a b => .leaf (W s g.slipped
          (st.grow dir (deadIx s.alice.masks) ⟨vw, replyOf vw b, ackOf echo vw a b⟩ (chunkOf a)
            (chunkOf b))))
        (acompile h dir W s mm g st idle)
  | _, s, mm, g, st, .confirm i next =>
    match memoFind i mm with
    | some ok =>
      acompile h dir W (step s (.confirm i ok)) mm (g.answered dir s i ok st.cells) st
        (next (gives s i ok))
    | none => acompile h dir W s mm g st (next false)
  | _, s, mm, g, st, .restartA next => acompile h dir W (step s .restartA) mm g st next
  | _, s, mm, g, st, .restartB next => acompile h dir W (step s .restartB) mm g st next
  | _, s, mm, g, st, .solo i key tg next =>
    .solo i key tg (W s g ⟨st.cells, true, st.log⟩)
      (acompile h dir W (step s (.stray i)) mm g st next)

/-- The game with an observer from the start: `p` shared spare masks. -/
def watch (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (W : Sys → Watch → State d v w c m → Bool) (p : Nat) {r : Nat} (plan : APlan d v w c m r) :
    Retry.Exp ((d + v) + c) w m r :=
  acompile h dir W (init p) [] Watch.start State.start plan

/-- Verdict "the ledger diverged from the game's stock of masks". -/
def slipW (_ : Sys) (g : Watch) (_ : State d v w c m) : Bool := g.slip

/-- Verdict "Alice issued the key of a piece that she does not have in the game". -/
def gapW (_ : Sys) (g : Watch) (_ : State d v w c m) : Bool := g.gap

/-- Verdict "Alice issued the key of an attempt that Bob rejected". -/
def wrongW (_ : Sys) (g : Watch) (_ : State d v w c m) : Bool := g.wrong

end Game

/-! ## The game with an observer is the same game -/

section Agree

variable {d v w c m : Nat}

/-- If the verdict looks at neither the ledger nor the observer's records, the game with an
observer coincides with the game of `Resume.lean`: the same experiment tree. -/
theorem acompile_eq (h : BitVec d → BitVec v) (dir : Nat → Bool)
    (V : State d v w c m → Bool) : ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys)
      (mm : Memo) (g : Watch) (st : State d v w c m),
      acompile h dir (fun _ _ st => V st) s mm g st plan = compile h dir V st (sim dir s mm plan)
  | _, .done, _, _, _, _ => rfl
  | _, .send n x next, s, mm, g, st => by
    rw [acompile, sim]
    split
    · exact acompile_eq h dir V (next (0, 0)) s mm g st
    · rw [compile]
      exact acompile_eq h dir V (next _) s mm g _
  | _, .deliver n p next, s, mm, g, st => by
    rw [acompile, sim]
    split
    · exact acompile_eq h dir V (next false) s mm g st
    · rw [compile]
      exact acompile_eq h dir V (next _) s mm g _
  | _, .attempt i attack echo next idle, s, mm, g, st => by
    rw [acompile, sim]
    split
    · rw [compile]
      congr 1
      · funext vw a b
        exact acompile_eq h dir V (next vw (replyOf vw b)) _ _ _ _
      · exact acompile_eq h dir V idle s mm _ st
    · rw [compile]
      congr 1
      exact acompile_eq h dir V idle s mm g st
  | _, .confirm i next, s, mm, g, st => by
    rw [acompile, sim]
    cases memoFind i mm with
    | some ok => exact acompile_eq h dir V (next _) _ mm _ st
    | none => exact acompile_eq h dir V (next false) s mm g st
  | _, .restartA next, s, mm, g, st => by
    rw [acompile, sim]
    exact acompile_eq h dir V next _ mm g st
  | _, .restartB next, s, mm, g, st => by
    rw [acompile, sim]
    exact acompile_eq h dir V next _ mm g st
  | _, .solo i key tg next, s, mm, g, st => by
    rw [acompile, sim, compile]
    congr 1
    exact acompile_eq h dir V next _ mm g st

/-- The same from the start of the game. -/
theorem watch_eq (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool)
    (p : Nat) {r : Nat} (plan : APlan d v w c m r) :
    watch h dir (fun _ _ st => V st) p plan = compile h dir V State.start (play dir p plan) :=
  acompile_eq h dir V plan (init p) [] Watch.start State.start

end Agree

/-! ## Count by steps -/

section Steps

variable {K : Type} {g w m : Nat}

theorem realX_leaf (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat} (b : Bool) (k : K)
    (pool : List (MCell w)) :
    realX hash (.leaf b : Exp g w m r) k pool =
      (if b then 1 else 0) * (roundSize (g + (w + w)) m)^r := rfl

theorem realX_round (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat} (i : Nat)
    (attack : Attack (g + (w + w)) m w)
    (ack : View (g + (w + w)) m w → BitVec g → BitVec g → Bool)
    (next : View (g + (w + w)) m w → BitVec g → BitVec g → Exp g w m r) (idle : Exp g w m r)
    (k : K) (pool : List (MCell w)) :
    realX hash (.round i attack ack next idle) k pool =
      tryRound (afterR ack (fun v a b ps => realX hash (next v a b) k ps))
        (fun rest => roundSize (g + (w + w)) m * realX hash idle k rest)
        hash attack k (modifyAt takeRound (none, none) i pool).1
        (modifyAt takeRound (none, none) i pool).2 := rfl

theorem realX_solo (hash : K → BitVec (g + (w + w)) → BitVec w) {r : Nat} (i : Nat)
    (key : BitVec (g + (w + w))) (tg : BitVec w) (caught : Bool) (next : Exp g w m r) (k : K)
    (pool : List (MCell w)) :
    realX hash (.solo i key tg caught next) k pool =
      trySolo ((if caught then 1 else 0) * (roundSize (g + (w + w)) m)^(r+1))
        (fun rest => roundSize (g + (w + w)) m * realX hash next k rest) (hash k) key tg
        (modifyAt takeSolo none i pool).1 (modifyAt takeSolo none i pool).2 := rfl

/-- An attempt after which the count is always zero has count zero. -/
theorem tryRound_zero
    (after : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (cell : MCell w) (rest : List (MCell w))
    (ha : ∀ rs vw y z, after rs vw y z = 0) (hs : ∀ rs, skip rs = 0) :
    tryRound after skip hash attack k cell rest = 0 := by
  obtain ⟨oa, ob⟩ := cell
  cases oa with
  | none => exact hs rest
  | some a =>
    show mass (words (g + (w + w))) (fun key =>
      mass (tapes (words (g + (w + w))) m) (fun masks =>
        after rest (tryView hash attack k a ob key masks) key
          (theirKey hash attack k a ob key masks))) = 0
    refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + (w + w))) m)
      (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ha _ _ _ _))) ?_
    rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- The count of an attempt is monotone in the count of the continuations. -/
theorem tryRound_mono
    (after after' : List (MCell w) → View (g + (w + w)) m w → BitVec (g + (w + w)) →
      BitVec (g + (w + w)) → Nat) (skip skip' : List (MCell w) → Nat)
    (hash : K → BitVec (g + (w + w)) → BitVec w) (attack : Attack (g + (w + w)) m w) (k : K)
    (cell : MCell w) (rest : List (MCell w))
    (ha : ∀ rs vw y z, after rs vw y z ≤ after' rs vw y z) (hs : ∀ rs, skip rs ≤ skip' rs) :
    tryRound after skip hash attack k cell rest ≤
      tryRound after' skip' hash attack k cell rest := by
  obtain ⟨oa, ob⟩ := cell
  cases oa with
  | none => exact hs rest
  | some a =>
    show mass (words (g + (w + w))) (fun key =>
      mass (tapes (words (g + (w + w))) m) (fun masks =>
        after rest (tryView hash attack k a ob key masks) key
          (theirKey hash attack k a ob key masks))) ≤
      mass (words (g + (w + w))) (fun key =>
        mass (tapes (words (g + (w + w))) m) (fun masks =>
          after' rest (tryView hash attack k a ob key masks) key
            (theirKey hash attack k a ob key masks)))
    exact mass_mono _ (fun key => mass_mono _ (fun masks => ha _ _ _ _))

theorem trySolo_zero (accept : Nat) (cont : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : accept = 0)
    (hc : ∀ rs, cont rs = 0) : trySolo accept cont hf key tg ob rest = 0 := by
  cases ob with
  | none => exact hc rest
  | some b =>
    show (if tag hf b key = tg then accept else cont rest) = 0
    split
    · exact ha
    · exact hc rest

theorem trySolo_mono (accept accept' : Nat) (cont cont' : List (MCell w) → Nat)
    (hf : BitVec (g + (w + w)) → BitVec w) (key : BitVec (g + (w + w))) (tg : BitVec w)
    (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : accept ≤ accept')
    (hc : ∀ rs, cont rs ≤ cont' rs) :
    trySolo accept cont hf key tg ob rest ≤ trySolo accept' cont' hf key tg ob rest := by
  cases ob with
  | none => exact hc rest
  | some b =>
    show (if tag hf b key = tg then accept else cont rest) ≤
      (if tag hf b key = tg then accept' else cont' rest)
    split
    · exact ha
    · exact hc rest

end Steps

/-! ## An actual false issue is contained in the match event -/

section Wrong

variable {K : Type} {d v w c m : Nat}

/-- Relation of the observer's records to the log. If an issue of the key of a rejected
attempt is marked, the log contains a false confirmation. If, for an attempt rejected by Bob,
the assigned string coincides with Alice's string, the log contains a false confirmation. -/
def Jinv (mm : Memo) (g : Watch) (log : List (Event d v w c m)) : Prop :=
  (g.wrong = true → falseAckIn log = true) ∧
    ∀ i, memoFind i mm = some true → rejOf i g.rej = true → falseAckIn log = true

theorem jinv_start : Jinv (d := d) (v := v) (w := w) (c := c) (m := m) [] Watch.start [] :=
  ⟨fun e => (nomatch e), fun _ e _ => (nomatch e)⟩

/-- Alice issues a key only when the string matched. -/
theorem gives_ok (s : Sys) (i : Nat) (ok : Bool) (hg : gives s i ok = true) : ok = true := by
  cases ok
  · exact hg
  · rfl

/-- The event "on delivery of an answer, Alice issued the key of an attempt that Bob rejected"
implies the event "the log contains an attempt rejected by Bob for which the assigned string
matched Alice's string": there are no more variants with the first than with the second, for
any hash key, stock and strategy, from any state where the observer's records agree with the
log (`Jinv`); at the start of the game this holds (`jinv_start`). -/
theorem wrong_le (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (k : K) :
    ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys) (mm : Memo) (g : Watch)
      (st : State d v w c m) (pool : List (MCell w)), Jinv mm g st.log →
      realX hash (acompile h dir wrongW s mm g st plan) k pool ≤
        realX hash (acompile h dir (fun _ _ st => falseAckV st) s mm g st plan) k pool
  | r, .done, s, mm, g, st, pool, inv => by
    rw [acompile, acompile, realX_leaf, realX_leaf]
    show (if g.wrong = true then 1 else 0) * _ ≤ (if falseAckIn st.log = true then 1 else 0) * _
    by_cases e : g.wrong = true
    · rw [ite_eq_left e, ite_eq_left (inv.1 e)]
      exact Nat.le_refl _
    · rw [ite_eq_right e, Nat.zero_mul]
      exact Nat.zero_le _
  | _, .send n x next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    split
    · exact wrong_le hash h dir k (next (0, 0)) s mm g st pool inv
    · exact wrong_le hash h dir k (next _) s mm g _ pool inv
  | _, .deliver n p next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    split
    · exact wrong_le hash h dir k (next false) s mm g st pool inv
    · exact wrong_le hash h dir k (next _) s mm g _ pool inv
  | _, .attempt i attack echo next idle, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    split
    · rw [realX_round, realX_round]
      refine tryRound_mono _ _ _ _ hash attack k _ _ (fun rs vw y z => ?_) (fun rs => ?_)
      · unfold afterR
        refine wrong_le hash h dir k (next vw _) _ _ _ _ _ ⟨?_, ?_⟩
        · intro e
          show (!vw.2.2 && ackOf echo vw (outOf y) (outOf z) || falseAckIn st.log) = true
          rw [inv.1 e, Bool.or_true]
        · intro j hm hr
          show (!vw.2.2 && ackOf echo vw (outOf y) (outOf z) || falseAckIn st.log) = true
          by_cases e : i = j
          · subst e
            have hm' : (if (echo vw (replyOf vw (outOf z))).isSome = true
                then some (ackOf echo vw (outOf y) (outOf z)) else none) = some true := by
              have hm2 : (if i = i then (if (echo vw (replyOf vw (outOf z))).isSome = true
                  then some (ackOf echo vw (outOf y) (outOf z)) else none)
                  else memoFind i mm) = some true := hm
              rw [ite_eq_left rfl] at hm2
              exact hm2
            have hr' : (!vw.2.2) = true := by
              have hr2 : (if i = i then !vw.2.2 else rejOf i g.rej) = true := hr
              rw [ite_eq_left rfl] at hr2
              exact hr2
            have hak : ackOf echo vw (outOf y) (outOf z) = true := by
              by_cases hs : (echo vw (replyOf vw (outOf z))).isSome = true
              · rw [ite_eq_left hs] at hm'
                exact Option.some.inj hm'
              · rw [ite_eq_right hs] at hm'
                cases hm'
            rw [hr', hak]
            rfl
          · have hm2 : (if i = j then (if (echo vw (replyOf vw (outOf z))).isSome = true
                then some (ackOf echo vw (outOf y) (outOf z)) else none)
                else memoFind j mm) = some true := hm
            have hr2 : (if i = j then !vw.2.2 else rejOf j g.rej) = true := hr
            rw [ite_eq_right e] at hm2 hr2
            rw [inv.2 j hm2 hr2, Bool.or_true]
      · exact Nat.mul_le_mul_left _ (wrong_le hash h dir k idle s mm _ st rs inv)
    · rw [realX_round, realX_round]
      refine tryRound_mono _ _ _ _ hash attack k _ _ (fun rs vw y z => ?_) (fun rs => ?_)
      · show realX hash (.leaf (wrongW s g.slipped _)) k _ ≤
          realX hash (.leaf (falseAckV (st.grow dir (deadIx s.alice.masks)
            ⟨vw, replyOf vw (outOf z), ackOf echo vw (outOf y) (outOf z)⟩ (chunkOf (outOf y))
            (chunkOf (outOf z))))) k _
        rw [realX_leaf, realX_leaf]
        show (if g.wrong = true then 1 else 0) * _ ≤
          (if (!vw.2.2 && ackOf echo vw (outOf y) (outOf z) || falseAckIn st.log) = true
            then 1 else 0) * _
        by_cases e : g.wrong = true
        · rw [ite_eq_left e, inv.1 e, Bool.or_true, ite_eq_left rfl]
          exact Nat.le_refl _
        · rw [ite_eq_right e, Nat.zero_mul]
          exact Nat.zero_le _
      · exact Nat.mul_le_mul_left _ (wrong_le hash h dir k idle s mm g st rs inv)
  | _, .confirm i next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    cases hm : memoFind i mm with
    | none => exact wrong_le hash h dir k (next false) s mm g st pool inv
    | some ok =>
      refine wrong_le hash h dir k (next _) _ mm _ st pool ⟨?_, inv.2⟩
      intro e
      have e2 : (g.wrong || (gives s i ok && rejOf i g.rej)) = true := e
      by_cases e3 : g.wrong = true
      · exact inv.1 e3
      · have e4 : (gives s i ok && rejOf i g.rej) = true := by
          cases hw : g.wrong
          · rw [hw] at e2
            exact e2
          · exact absurd hw e3
        have hgv : gives s i ok = true := by
          cases hx : gives s i ok
          · rw [hx] at e4
            cases e4
          · rfl
        have hrj : rejOf i g.rej = true := by
          rw [hgv] at e4
          exact e4
        have hok : ok = true := gives_ok s i ok hgv
        subst hok
        exact inv.2 i hm hrj
  | _, .restartA next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    exact wrong_le hash h dir k next _ mm g st pool inv
  | _, .restartB next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile]
    exact wrong_le hash h dir k next _ mm g st pool inv
  | _, .solo i key tg next, s, mm, g, st, pool, inv => by
    rw [acompile, acompile, realX_solo, realX_solo]
    refine trySolo_mono _ _ _ _ _ key tg _ _ ?_ (fun rs => ?_)
    · show (if g.wrong = true then 1 else 0) * _ ≤
        (if falseAckIn st.log = true then 1 else 0) * _
      by_cases e : g.wrong = true
      · rw [ite_eq_left e, ite_eq_left (inv.1 e)]
        exact Nat.le_refl _
      · rw [ite_eq_right e, Nat.zero_mul]
        exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (wrong_le hash h dir k next _ mm g st rs inv)

/-- Actual false key issue under deferred confirmation and restarts. The model is the same as
in `Resume.resume_false_ack_bound`. The event: on delivery of an answer, Alice issued the key
of an attempt that Bob rejected. The fraction of variants with this event is at most
`r / 2^c + 4r · (1 / 2^(d+v+c+2w) + share / keys.length)`, where `r` is the number of attempts
and adversary's own sendings. The inequality is written multiplied by `2^c`. The adversary chooses
the string for an attempt no later than Bob's answer to it. Issues after an adversary's own sending
accepted by Bob are not counted: the game ends on it. The bound is given for a ready shared
secret; it is not carried over to the whole work with an initial session. -/
theorem false_issue_bound {share : Nat} {keys : List K}
    {hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w} (xu : ExactXU keys hash share)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (p : Nat) {r : Nat}
    (plan : APlan d v w c m r) (incomplete : plan.Incomplete) :
    2^c * ((keys.length * 2^(((d + v) + c) + (w + w)))^r * (2^((d + v) + c))^r *
        realSum keys hash (start p) (watch h dir wrongW p plan)) ≤
      (keys.length * 2^(((d + v) + c) + (w + w)))^r *
          (keys.length * (cellsSize (mconc w) (start p) * (r * vol d v w c m r))) +
        2^c * (cellsSize (mconc w) (start p) * slack keys share ((d + v) + c) w m r) := by
  have le : realSum keys hash (start p) (watch h dir wrongW p plan) ≤
      realSum keys hash (start p) (compile h dir falseAckV State.start (play dir p plan)) := by
    rw [← watch_eq h dir falseAckV p plan]
    unfold realSum
    exact mass_mono _ (fun k => Confirm.Loss.cellsSum_mono _ _ (fun pool =>
      wrong_le hash h dir k plan (init p) [] Watch.start State.start pool jinv_start))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))
    (resume_false_ack_bound xu h dir p plan incomplete)

end Wrong

/-! ## Ledger and the game's stock of masks -/

section Lists

theorem four (j n : Nat) : j < n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j := by omega

theorem look_ge {α : Type} (dflt : α) : ∀ (j : Nat) (l : List α), l.length ≤ j →
    look dflt j l = dflt
  | _, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | j+1, _ :: l, h => look_ge dflt j l (Nat.le_of_succ_le_succ h)

theorem look_len0 {α : Type} (dflt a b : α) : ∀ (j : Nat) (l : List α), j = l.length →
    look dflt j (l ++ [a, b]) = a
  | _, [], h => by subst h; rfl
  | 0, _ :: _, h => nomatch h
  | j+1, _ :: l, h => look_len0 dflt a b j l (Nat.succ.inj h)

theorem look_len1 {α : Type} (dflt a b : α) : ∀ (j : Nat) (l : List α), j = l.length + 1 →
    look dflt j (l ++ [a, b]) = b
  | _, [], h => by subst h; rfl
  | 0, _ :: _, h => nomatch h
  | j+1, _ :: l, h => look_len1 dflt a b j l (Nat.succ.inj h)

theorem look_len2 {α : Type} (dflt a b : α) (j : Nat) (l : List α) (h : l.length + 2 ≤ j) :
    look dflt j (l ++ [a, b]) = dflt :=
  look_ge dflt j _ (by rw [List.length_append]; exact h)

theorem look_snoc {α : Type} (dflt a : α) : ∀ (j : Nat) (l : List α), j = l.length →
    look dflt j (l ++ [a]) = a
  | _, [], h => by subst h; rfl
  | 0, _ :: _, h => nomatch h
  | j+1, _ :: l, h => look_snoc dflt a j l (Nat.succ.inj h)

theorem upd_keep {α : Type} (dflt : α) (f : α → α) : ∀ (j : Nat) (l : List α),
    f (look dflt j l) = look dflt j l → f dflt = dflt → upd f j l = l
  | _, [], _, _ => rfl
  | 0, a :: l, h, _ => by
    show f a :: l = a :: l
    rw [show f a = a from h]
  | j+1, a :: l, h, hd => by
    show a :: upd f j l = a :: l
    rw [upd_keep dflt f j l h hd]

theorem modifyAt_snd {α β : Type} (f : α → β × α) (dflt : β) : ∀ (n : Nat) (l : List α),
    (modifyAt f dflt n l).2 = upd (fun a => (f a).2) n l
  | n, [] => by cases n <;> rfl
  | 0, _ :: _ => rfl
  | n+1, a :: l => by
    show a :: (modifyAt f dflt n l).2 = a :: upd (fun a => (f a).2) n l
    rw [modifyAt_snd f dflt n l]

theorem modifyAt_fst {α β : Type} (f : α → β × α) (dflt : β) (c0 : α) (hc : (f c0).1 = dflt) :
    ∀ (n : Nat) (l : List α), (modifyAt f dflt n l).1 = (f (look c0 n l)).1
  | n, [] => by
    cases n <;> exact hc.symm
  | 0, _ :: _ => rfl
  | n+1, _ :: l => modifyAt_fst f dflt c0 hc n l

theorem deadIx_spec : ∀ l : List Slot,
    look Slot.off (deadIx l) l = .used ∨ deadIx l = l.length
  | [] => Or.inr rfl
  | .used :: _ => Or.inl rfl
  | .wait :: l => by
    cases deadIx_spec l with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (congrArg (· + 1) h)
  | .spare :: l => by
    cases deadIx_spec l with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (congrArg (· + 1) h)
  | .off :: l => by
    cases deadIx_spec l with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (congrArg (· + 1) h)

end Lists

section Fit

variable {w : Nat}

theorem takeRound_some (cl : MCell w) (h : cl.1 ≠ none) : (takeRound cl).2 = (none, none) := by
  obtain ⟨oa, ob⟩ := cl
  cases oa with
  | none => exact absurd rfl h
  | some a => rfl

theorem takeRound_fst (cl : MCell w) (a : BitVec w) (h : cl.1 = some a) :
    (takeRound cl).1 = (some a, cl.2) := by
  obtain ⟨oa, ob⟩ := cl
  have h' : oa = some a := h
  subst h'
  rfl

theorem takeRound_none (cl : MCell w) (h : cl.1 = none) : takeRound cl = ((none, none), cl) := by
  obtain ⟨oa, ob⟩ := cl
  have h' : oa = none := h
  subst h'
  rfl

/-- Pending attempts fit the game's stock: the mask of each is already consumed, and its
places in the list exist; if the assigned string coincides with Alice's string, then under the
places that are still waiting Alice of the game has masks. -/
def PendS (masks : List Slot) (mm : Memo) (pool : List (MCell w)) : List Pend → Prop
  | [] => True
  | e :: l => look Slot.off e.mask masks = .used ∧ e.born + 1 < masks.length ∧
      (memoFind e.mask mm = some true →
        (look Slot.off e.born masks = .wait → (look (none, none) e.born pool).1 ≠ none) ∧
        (look Slot.off (e.born + 1) masks = .wait →
          (look (none, none) (e.born + 1) pool).1 ≠ none)) ∧
      PendS masks mm pool l

/-- The ledger fits the game's stock of masks. The lists have the same length. Under a number
where Alice's mask is spare by the ledger, Alice of the game has a mask; where it is consumed,
she does not. Bob's mask is spare by the ledger exactly when Bob of the game has it. Pending
attempts fit the stock. -/
def FitS (s : Sys) (mm : Memo) (pool : List (MCell w)) : Prop :=
  s.alice.masks.length = pool.length ∧ s.bob.masks.length = pool.length ∧
    (∀ j, look Slot.off j s.alice.masks = .spare → (look (none, none) j pool).1 ≠ none) ∧
    (∀ j, look Slot.off j s.alice.masks = .used → (look (none, none) j pool).1 = none) ∧
    (∀ j, look Slot.off j s.bob.masks = .spare ↔ (look (none, none) j pool).2 ≠ none) ∧
    PendS s.alice.masks mm pool s.alice.pend

/-- A stock of shared masks: under each number the two sides have the same mask. -/
def Common : List (MCell w) → Prop
  | [] => True
  | cl :: l => (∃ x, cl = (some x, some x)) ∧ Common l

theorem look_replicate {α : Type} (dflt a : α) : ∀ (n j : Nat),
    look dflt j (List.replicate n a) = if j < n then a else dflt
  | 0, _ => rfl
  | n+1, 0 => rfl
  | n+1, j+1 => by
    show look dflt j (List.replicate n a) = _
    rw [look_replicate dflt a n j]
    by_cases h : j < n
    · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

theorem common_look : ∀ (pool : List (MCell w)), Common pool → ∀ j,
    (j < pool.length → (look (none, none) j pool).1 ≠ none ∧ (look (none, none) j pool).2 ≠ none)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | cl :: l, ok, 0, _ => by
    obtain ⟨x, e⟩ := ok.1
    subst e
    exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  | cl :: l, ok, j+1, h => common_look l ok.2 j (Nat.lt_of_succ_lt_succ h)

/-- Start: the ledger of `p` shared spare masks fits the stock of `p` shared masks. -/
theorem fitS_init (pool : List (MCell w)) (ok : Common pool) : FitS (init pool.length) [] pool := by
  refine ⟨List.length_replicate, List.length_replicate, ?_, ?_, ?_, trivial⟩
  · intro j hj
    have hj2 : look Slot.off j (List.replicate pool.length Slot.spare) = .spare := hj
    rw [look_replicate] at hj2
    by_cases h : j < pool.length
    · exact (common_look pool ok j h).1
    · rw [ite_eq_right h] at hj2
      cases hj2
  · intro j hj
    have hj2 : look Slot.off j (List.replicate pool.length Slot.spare) = .used := hj
    rw [look_replicate] at hj2
    by_cases h : j < pool.length
    · rw [ite_eq_left h] at hj2
      cases hj2
    · rw [ite_eq_right h] at hj2
      cases hj2
  · intro j
    show look Slot.off j (List.replicate pool.length Slot.spare) = .spare ↔ _
    rw [look_replicate]
    by_cases h : j < pool.length
    · rw [ite_eq_left h]
      exact ⟨fun _ => (common_look pool ok j h).2, fun _ => rfl⟩
    · rw [ite_eq_right h, look_ge _ j pool (Nat.le_of_not_lt h)]
      exact ⟨fun e => (nomatch e), fun e => absurd rfl e⟩

/-- Transfer of the pending-attempts property to a new ledger and a new stock: the list of
masks has not become shorter, consumed masks remain consumed, pending places were pending
before, and Alice's mask under such a place has not disappeared. -/
theorem pendS_mono (masks masks' : List Slot) (mm : Memo) (pool pool' : List (MCell w))
    (hl : masks.length ≤ masks'.length)
    (hu : ∀ j, look Slot.off j masks = .used → look Slot.off j masks' = .used)
    (hw : ∀ j, j < masks.length → look Slot.off j masks' = .wait →
      look Slot.off j masks = .wait ∧
        ((look (none, none) j pool).1 ≠ none → (look (none, none) j pool').1 ≠ none)) :
    ∀ l : List Pend, PendS masks mm pool l → PendS masks' mm pool' l
  | [], _ => trivial
  | _ :: l, h =>
    ⟨hu _ h.1, Nat.lt_of_lt_of_le h.2.1 hl,
      fun hm => ⟨fun hx => (hw _ (Nat.lt_of_succ_lt h.2.1) hx).2
          ((h.2.2.1 hm).1 (hw _ (Nat.lt_of_succ_lt h.2.1) hx).1),
        fun hx => (hw _ h.2.1 hx).2 ((h.2.2.1 hm).2 (hw _ h.2.1 hx).1)⟩,
      pendS_mono masks masks' mm pool pool' hl hu hw l h.2.2.2⟩

theorem pendS_drop (masks : List Slot) (mm : Memo) (pool : List (MCell w)) (i : Nat) :
    ∀ l : List Pend, PendS masks mm pool l → PendS masks mm pool (dropP i l)
  | [], _ => trivial
  | e :: l, h => by
    show PendS masks mm pool (if e.mask = i then dropP i l else e :: dropP i l)
    split
    · exact pendS_drop masks mm pool i l h.2.2.2
    · exact ⟨h.1, h.2.1, h.2.2.1, pendS_drop masks mm pool i l h.2.2.2⟩

theorem pendS_find (masks : List Slot) (mm : Memo) (pool : List (MCell w)) (i : Nat) :
    ∀ (l : List Pend) (e : Pend), PendS masks mm pool l → findP i l = some e →
      e.mask = i ∧ (memoFind i mm = some true →
        (look Slot.off e.born masks = .wait → (look (none, none) e.born pool).1 ≠ none) ∧
        (look Slot.off (e.born + 1) masks = .wait →
          (look (none, none) (e.born + 1) pool).1 ≠ none))
  | [], _, _, h => nomatch h
  | q :: l, e, ok, h => by
    have h2 : (if q.mask = i then some q else findP i l) = some e := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      have e' : q = e := Option.some.inj h2
      subst e'
      exact ⟨eq, fun hm => ok.2.2.1 (eq ▸ hm)⟩
    · rw [ite_eq_right eq] at h2
      exact pendS_find masks mm pool i l e ok.2.2.2 h2

/-- A new memo entry under the number of a spare mask does not affect pending attempts: their
masks are consumed. -/
theorem pendS_memo (masks : List Slot) (mm : Memo) (pool : List (MCell w)) (i : Nat)
    (mv : Option Bool) (sp : look Slot.off i masks = .spare) :
    ∀ l : List Pend, PendS masks mm pool l → PendS masks ((i, mv) :: mm) pool l
  | [], _ => trivial
  | e :: l, h => by
    refine ⟨h.1, h.2.1, fun hm => h.2.2.1 ?_, pendS_memo masks mm pool i mv sp l h.2.2.2⟩
    have ne : ¬ i = e.mask := by
      intro e'
      have hu := h.1
      rw [← e', sp] at hu
      cases hu
    have hm2 : (if i = e.mask then mv else memoFind e.mask mm) = some true := hm
    rw [ite_eq_right ne] at hm2
    exact hm2

theorem burn_spare (x : Slot) : burn x ≠ .spare := by
  cases x <;> exact fun e => (nomatch e)

theorem burn_used (x : Slot) (h : x = .used) : burn x = .used := by
  subst h
  rfl

theorem burn_wait (x : Slot) (h : burn x = .wait) : x = .wait := by
  cases x
  · rfl
  · cases h
  · cases h
  · cases h

theorem newCell_fst (ack acc : Bool) (a b : BitVec w) :
    (newCell ack acc a b).1 ≠ none ↔ ack = true := by
  cases ack
  · exact ⟨fun e => absurd rfl e, fun e => (nomatch e)⟩
  · exact ⟨fun _ => rfl, fun _ e => nomatch e⟩

theorem newCell_snd (ack acc : Bool) (a b : BitVec w) :
    (newCell ack acc a b).2 ≠ none ↔ acc = true := by
  cases acc
  · exact ⟨fun e => absurd rfl e, fun e => (nomatch e)⟩
  · exact ⟨fun _ => rfl, fun _ e => nomatch e⟩

theorem fresh_spare (b : Bool) : fresh b = .spare ↔ b = true := by
  cases b
  · exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Transition "attempt". If the ledger fits the stock and Alice's mask under number `i` is
spare by the ledger, then after an attempt that took place the ledger again fits the game's
stock. Conditions on what is substituted from the game: Bob accepts an attempt only if he has
the mask under this number; the memo says "matched" only if Alice of the game received new
masks. -/
theorem fitS_attempt {g : Nat} (s : Sys) (mm : Memo) (pool : List (MCell w)) (i : Nat)
    (fit : FitS s mm pool) (sp : look Slot.off i s.alice.masks = .spare) (acc ack : Bool)
    (mv : Option Bool) (hm : mv = some true → ack = true)
    (hacc : acc = true → (look (none, none) i pool).2 ≠ none) (y z : BitVec (g + (w + w))) :
    FitS (step s (.attempt i acc)) ((i, mv) :: mm)
      (grown (upd (fun cl => (takeRound cl).2) i pool) ack acc y z) := by
  obtain ⟨la, lb, hsp, hus, hbob, hp⟩ := fit
  have hAi : (look (none, none) i pool).1 ≠ none := hsp i sp
  have e1 : (step s (.attempt i acc)).alice.masks =
      upd burn i s.alice.masks ++ [.wait, .wait] := by
    rw [step_attempt, ite_eq_left sp]
  have e2 : (step s (.attempt i acc)).bob.masks =
      upd burn i s.bob.masks ++ [fresh (acc && bobHas s i), fresh (acc && bobHas s i)] := by
    rw [step_attempt, ite_eq_left sp]
  have e3 : (step s (.attempt i acc)).alice.pend =
      ⟨i, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend := by
    rw [step_attempt, ite_eq_left sp]
  have lR : (upd (fun cl : MCell w => (takeRound cl).2) i pool).length = pool.length :=
    upd_length _ _ _
  have lookR : ∀ j, look (none, none) j (upd (fun cl : MCell w => (takeRound cl).2) i pool) =
      if j = i then (none, none) else look (none, none) j pool := by
    intro j
    rw [look_upd (none, none) (fun cl : MCell w => (takeRound cl).2) rfl]
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact takeRound_some _ hAi
    · rw [ite_eq_right e, ite_eq_right e]
  have accHas : acc = true → bobHas s i = true := by
    intro ha
    exact decide_eq_true ((hbob i).mpr (hacc ha))
  show FitS _ _ (upd (fun cl : MCell w => (takeRound cl).2) i pool ++
    [newCell ack acc (maskOne y) (maskOne z), newCell ack acc (maskTwo y) (maskTwo z)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, List.length_append, List.length_append, upd_length, lR, la]
    rfl
  · rw [e2, List.length_append, List.length_append, upd_length, lR, lb]
    rfl
  · intro j hj
    rw [e1] at hj
    rcases four j s.alice.masks.length with h | h | h | h
    · rw [look_append Slot.off j _ _ (by rw [upd_length]; exact h),
        look_upd Slot.off burn rfl] at hj
      rw [look_append (none, none) j _ _ (by rw [lR, ← la]; exact h), lookR]
      by_cases e : j = i
      · rw [ite_eq_left e] at hj
        exact absurd hj (burn_spare _)
      · rw [ite_eq_right e] at hj ⊢
        exact hsp j hj
    · rw [look_len0 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
    · rw [look_len1 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
    · rw [look_len2 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
  · intro j hj
    rw [e1] at hj
    rcases four j s.alice.masks.length with h | h | h | h
    · rw [look_append Slot.off j _ _ (by rw [upd_length]; exact h),
        look_upd Slot.off burn rfl] at hj
      rw [look_append (none, none) j _ _ (by rw [lR, ← la]; exact h), lookR]
      by_cases e : j = i
      · rw [ite_eq_left e]
      · rw [ite_eq_right e] at hj ⊢
        exact hus j hj
    · rw [look_len0 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
    · rw [look_len1 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
    · rw [look_len2 Slot.off _ _ j _ (by rw [upd_length]; exact h)] at hj
      cases hj
  · intro j
    rw [e2]
    have lab : s.bob.masks.length = s.alice.masks.length := lb.trans la.symm
    rcases four j s.alice.masks.length with h | h | h | h
    · rw [look_append Slot.off j _ _ (by rw [upd_length, lab]; exact h),
        look_upd Slot.off burn rfl,
        look_append (none, none) j _ _ (by rw [lR, ← la]; exact h), lookR]
      by_cases e : j = i
      · rw [ite_eq_left e, ite_eq_left e]
        exact ⟨fun hb => absurd hb (burn_spare _), fun hn => absurd rfl hn⟩
      · rw [ite_eq_right e, ite_eq_right e]
        exact hbob j
    · rw [look_len0 Slot.off _ _ j _ (by rw [upd_length, lab]; exact h),
        look_len0 (none, none) _ _ j _ (by rw [lR, ← la]; exact h), fresh_spare, newCell_snd]
      constructor
      · intro hb
        cases ha : acc
        · rw [ha] at hb
          cases hb
        · rfl
      · intro ha
        rw [ha, accHas ha]
        rfl
    · rw [look_len1 Slot.off _ _ j _ (by rw [upd_length, lab]; exact h),
        look_len1 (none, none) _ _ j _ (by rw [lR, ← la]; exact h), fresh_spare, newCell_snd]
      constructor
      · intro hb
        cases ha : acc
        · rw [ha] at hb
          cases hb
        · rfl
      · intro ha
        rw [ha, accHas ha]
        rfl
    · rw [look_len2 Slot.off _ _ j _ (by rw [upd_length, lab]; exact h),
        look_len2 (none, none) _ _ j _ (by rw [lR, ← la]; exact h)]
      exact ⟨fun e => (nomatch e), fun e => absurd rfl e⟩
  · rw [e1, e3]
    have ilt : i < s.alice.masks.length :=
      look_lt Slot.off i _ (by rw [sp]; exact fun e => (nomatch e))
    have keep : PendS (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) ((i, mv) :: mm)
        (upd (fun cl : MCell w => (takeRound cl).2) i pool ++
          [newCell ack acc (maskOne y) (maskOne z), newCell ack acc (maskTwo y) (maskTwo z)])
        s.alice.pend := by
      refine pendS_mono s.alice.masks _ _ pool _ ?_ ?_ ?_ _ (pendS_memo _ mm pool i mv sp _ hp)
      · rw [List.length_append, upd_length]
        exact Nat.le_add_right _ _
      · intro j hj
        have jlt : j < s.alice.masks.length :=
          look_lt Slot.off j _ (by rw [hj]; exact fun e => (nomatch e))
        rw [look_append Slot.off j _ _ (by rw [upd_length]; exact jlt),
          look_upd Slot.off burn rfl, hj]
        split <;> rfl
      · intro j jlt hj
        rw [look_append Slot.off j _ _ (by rw [upd_length]; exact jlt),
          look_upd Slot.off burn rfl] at hj
        rw [look_append (none, none) j _ _ (by rw [lR, ← la]; exact jlt), lookR]
        by_cases e : j = i
        · rw [ite_eq_left e] at hj
          have hw := burn_wait _ hj
          rw [e, sp] at hw
          cases hw
        · rw [ite_eq_right e] at hj ⊢
          exact ⟨hj, fun x => x⟩
    refine ⟨?_, ?_, ?_, keep⟩
    · rw [look_append Slot.off i _ _ (by rw [upd_length]; exact ilt), look_upd Slot.off burn rfl,
        ite_eq_left rfl, sp]
      rfl
    · show s.alice.masks.length + 1 < (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]).length
      rw [List.length_append, upd_length]
      exact Nat.lt_succ_self _
    · intro hmv
      have hmv2 : (if i = i then mv else memoFind i mm) = some true := hmv
      rw [ite_eq_left rfl] at hmv2
      have hak : ack = true := hm hmv2
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [look_len0 (none, none) _ _ _ _ (by rw [lR, ← la])]
        exact (newCell_fst ack acc _ _).mpr hak
      · rw [look_len1 (none, none) _ _ _ _ (by rw [lR, ← la])]
        exact (newCell_fst ack acc _ _).mpr hak

theorem look_upd_pair {α : Type} (dflt : α) (f : α → α) (hf : f dflt = dflt) (b j : Nat)
    (l : List α) :
    look dflt j (upd f (b + 1) (upd f b l)) =
      if j = b + 1 ∨ j = b then f (look dflt j l) else look dflt j l := by
  rw [look_upd dflt f hf, look_upd dflt f hf]
  by_cases e1 : j = b + 1
  · have e2 : ¬ j = b := by omega
    rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left (Or.inl e1)]
  · by_cases e2 : j = b
    · rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left (Or.inr e2)]
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right (fun h => h.elim e1 e2)]

theorem grant_ne_wait (x : Slot) : grant x ≠ .wait := by
  cases x <;> exact fun e => (nomatch e)

theorem lapse_ne_wait (x : Slot) : lapse x ≠ .wait := by
  cases x <;> exact fun e => (nomatch e)

theorem grant_spare (x : Slot) (h : grant x = .spare) : x = .spare ∨ x = .wait := by
  cases x
  · exact Or.inr rfl
  · exact Or.inl rfl
  · cases h
  · cases h

theorem lapse_spare (x : Slot) (h : lapse x = .spare) : x = .spare := by
  cases x
  · cases h
  · rfl
  · cases h
  · cases h

theorem grant_used (x : Slot) (h : grant x = .used) : x = .used := by
  cases x
  · cases h
  · cases h
  · rfl
  · cases h

theorem lapse_used (x : Slot) (h : lapse x = .used) : x = .used := by
  cases x
  · cases h
  · cases h
  · rfl
  · cases h

/-- Transition "answer". If the ledger fits the stock and `ok` is what the memo stores for the
attempt under mask `i`, then after the answer the ledger again fits the stock: the answer does
not change the game's stock. -/
theorem fitS_confirm (s : Sys) (mm : Memo) (pool : List (MCell w)) (i : Nat) (ok : Bool)
    (fit : FitS s mm pool) (hm : memoFind i mm = some ok) :
    FitS (step s (.confirm i ok)) mm pool := by
  obtain ⟨la, lb, hsp, hus, hbob, hp⟩ := fit
  rw [step_confirm]
  cases hf : findP i s.alice.pend with
  | none => exact ⟨la, lb, hsp, hus, hbob, hp⟩
  | some e =>
    obtain ⟨_, cl⟩ := pendS_find _ mm pool i _ e hp hf
    cases ok with
    | false =>
      show FitS ⟨⟨upd lapse (e.born + 1) (upd lapse e.born s.alice.masks),
        upd lapseK e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩ mm pool
      refine ⟨?_, lb, ?_, ?_, hbob, ?_⟩
      · show (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)).length = pool.length
        rw [upd_length, upd_length]
        exact la
      · intro j hj
        have hj2 : look Slot.off j (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) =
          .spare := hj
        rw [look_upd_pair Slot.off lapse rfl] at hj2
        by_cases c : j = e.born + 1 ∨ j = e.born
        · rw [ite_eq_left c] at hj2
          exact hsp j (lapse_spare _ hj2)
        · rw [ite_eq_right c] at hj2
          exact hsp j hj2
      · intro j hj
        have hj2 : look Slot.off j (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) =
          .used := hj
        rw [look_upd_pair Slot.off lapse rfl] at hj2
        by_cases c : j = e.born + 1 ∨ j = e.born
        · rw [ite_eq_left c] at hj2
          exact hus j (lapse_used _ hj2)
        · rw [ite_eq_right c] at hj2
          exact hus j hj2
      · refine pendS_drop _ mm pool i _ (pendS_mono s.alice.masks _ mm pool pool ?_ ?_ ?_ _ hp)
        · rw [upd_length, upd_length]
          exact Nat.le_refl _
        · intro j hj
          rw [look_upd_pair Slot.off lapse rfl, hj]
          split <;> rfl
        · intro j _ hj
          rw [look_upd_pair Slot.off lapse rfl] at hj
          by_cases c : j = e.born + 1 ∨ j = e.born
          · rw [ite_eq_left c] at hj
            exact absurd hj (lapse_ne_wait _)
          · rw [ite_eq_right c] at hj
            exact ⟨hj, fun x => x⟩
    | true =>
      show FitS ⟨⟨upd grant (e.born + 1) (upd grant e.born s.alice.masks),
        upd issue e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩ mm pool
      refine ⟨?_, lb, ?_, ?_, hbob, ?_⟩
      · show (upd grant (e.born + 1) (upd grant e.born s.alice.masks)).length = pool.length
        rw [upd_length, upd_length]
        exact la
      · intro j hj
        have hj2 : look Slot.off j (upd grant (e.born + 1) (upd grant e.born s.alice.masks)) =
          .spare := hj
        rw [look_upd_pair Slot.off grant rfl] at hj2
        by_cases c : j = e.born + 1 ∨ j = e.born
        · rw [ite_eq_left c] at hj2
          cases grant_spare _ hj2 with
          | inl hs => exact hsp j hs
          | inr hw =>
            cases c with
            | inl c1 =>
              subst c1
              exact (cl hm).2 hw
            | inr c2 =>
              subst c2
              exact (cl hm).1 hw
        · rw [ite_eq_right c] at hj2
          exact hsp j hj2
      · intro j hj
        have hj2 : look Slot.off j (upd grant (e.born + 1) (upd grant e.born s.alice.masks)) =
          .used := hj
        rw [look_upd_pair Slot.off grant rfl] at hj2
        by_cases c : j = e.born + 1 ∨ j = e.born
        · rw [ite_eq_left c] at hj2
          exact hus j (grant_used _ hj2)
        · rw [ite_eq_right c] at hj2
          exact hus j hj2
      · refine pendS_drop _ mm pool i _ (pendS_mono s.alice.masks _ mm pool pool ?_ ?_ ?_ _ hp)
        · rw [upd_length, upd_length]
          exact Nat.le_refl _
        · intro j hj
          rw [look_upd_pair Slot.off grant rfl, hj]
          split <;> rfl
        · intro j _ hj
          rw [look_upd_pair Slot.off grant rfl] at hj
          by_cases c : j = e.born + 1 ∨ j = e.born
          · rw [ite_eq_left c] at hj
            exact absurd hj (grant_ne_wait _)
          · rw [ite_eq_right c] at hj
            exact ⟨hj, fun x => x⟩

/-- Transition "restart of Alice": the ledger still fits the stock. -/
theorem fitS_restartA (s : Sys) (mm : Memo) (pool : List (MCell w)) (fit : FitS s mm pool) :
    FitS (step s .restartA) mm pool := by
  obtain ⟨la, lb, hsp, hus, hbob, _⟩ := fit
  show FitS ⟨⟨s.alice.masks.map lapse, s.alice.keys.map lapseK, []⟩, s.bob, s.tries⟩ mm pool
  refine ⟨?_, lb, ?_, ?_, hbob, trivial⟩
  · show (s.alice.masks.map lapse).length = pool.length
    rw [List.length_map]
    exact la
  · intro j hj
    have hj2 : look Slot.off j (s.alice.masks.map lapse) = .spare := hj
    rw [look_map Slot.off lapse rfl] at hj2
    exact hsp j (lapse_spare _ hj2)
  · intro j hj
    have hj2 : look Slot.off j (s.alice.masks.map lapse) = .used := hj
    rw [look_map Slot.off lapse rfl] at hj2
    exact hus j (lapse_used _ hj2)

/-- Transition "adversary's own sending rejected by Bob": Bob consumes the mask both in the ledger
and in the game. -/
theorem fitS_stray (s : Sys) (mm : Memo) (pool : List (MCell w)) (i : Nat)
    (fit : FitS s mm pool) :
    FitS (step s (.stray i)) mm (upd (fun cl : MCell w => (takeSolo cl).2) i pool) := by
  obtain ⟨la, lb, hsp, hus, hbob, hp⟩ := fit
  have lookS : ∀ j, look (none, none) j (upd (fun cl : MCell w => (takeSolo cl).2) i pool) =
      if j = i then ((look (none, none) j pool).1, none) else look (none, none) j pool := by
    intro j
    rw [look_upd (none, none) (fun cl : MCell w => (takeSolo cl).2) rfl]
    rfl
  have fstS : ∀ j, (look (none, none) j (upd (fun cl : MCell w => (takeSolo cl).2) i pool)).1 =
      (look (none, none) j pool).1 := by
    intro j
    rw [lookS]
    split <;> rfl
  show FitS ⟨s.alice, ⟨upd burn i s.bob.masks, s.bob.keys⟩, s.tries⟩ mm _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s.alice.masks.length = (upd (fun cl : MCell w => (takeSolo cl).2) i pool).length
    rw [upd_length]
    exact la
  · show (upd burn i s.bob.masks).length = (upd (fun cl : MCell w => (takeSolo cl).2) i pool).length
    rw [upd_length, upd_length]
    exact lb
  · intro j hj
    rw [fstS]
    exact hsp j hj
  · intro j hj
    rw [fstS]
    exact hus j hj
  · intro j
    show look Slot.off j (upd burn i s.bob.masks) = .spare ↔ _
    rw [look_upd Slot.off burn rfl, lookS]
    by_cases e : j = i
    · rw [ite_eq_left e, ite_eq_left e]
      exact ⟨fun hb => absurd hb (burn_spare _), fun hn => absurd rfl hn⟩
    · rw [ite_eq_right e, ite_eq_right e]
      exact hbob j
  · refine pendS_mono s.alice.masks s.alice.masks mm pool _ (Nat.le_refl _) (fun _ x => x) ?_ _ hp
    intro j _ hj
    refine ⟨hj, fun x => ?_⟩
    rw [fstS]
    exact x

end Fit

/-! ## The ledger does not diverge from the game -/

section NoSlip

variable {K : Type} {d v w c m : Nat}

theorem trySolo_at (accept : Nat) (cont : List (MCell w) → Nat)
    (hf : BitVec (((d + v) + c) + (w + w)) → BitVec w) (key : BitVec (((d + v) + c) + (w + w)))
    (tg : BitVec w) (ob : Option (BitVec w)) (rest : List (MCell w)) (ha : accept = 0)
    (hc : cont rest = 0) : trySolo accept cont hf key tg ob rest = 0 := by
  cases ob with
  | none => exact hc
  | some b =>
    show (if tag hf b key = tg then accept else cont rest) = 0
    split
    · exact ha
    · exact hc

/-- Correspondence of the ledger and the game's stock of masks. If at the start the ledger
fits the stock (`FitS`), then there is no variant of Alice's private randomness in which the
observer marked a divergence: the ledger says the mask is spare, but the attempt did not take
place in the game; the attempt numbered `deadIx` took place; Bob accepted an attempt under a
mask that the ledger says he does not have. Holds for any hash key, adversary strategy and
data state. -/
theorem no_slip (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (k : K) :
    ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys) (mm : Memo) (g : Watch)
      (st : State d v w c m) (pool : List (MCell w)), FitS s mm pool → g.slip = false →
      realX hash (acompile h dir slipW s mm g st plan) k pool = 0
  | r, .done, s, mm, g, st, pool, _, gs => by
    rw [acompile, realX_leaf]
    show (if g.slip = true then 1 else 0) * _ = 0
    rw [gs]
    exact Nat.zero_mul _
  | _, .send n x next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · exact no_slip hash h dir k (next (0, 0)) s mm g st pool fit gs
    · exact no_slip hash h dir k (next _) s mm g _ pool fit gs
  | _, .deliver n p next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · exact no_slip hash h dir k (next false) s mm g st pool fit gs
    · exact no_slip hash h dir k (next _) s mm g _ pool fit gs
  | _, .attempt i attack echo next idle, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · rename_i sp
      rw [realX_round, modifyAt_snd,
        modifyAt_fst takeRound (none, none) (none, none) rfl i pool]
      have hAi : (look (none, none) i pool).1 ≠ none := fit.2.2.1 i sp
      cases ha : (look (none, none) i pool).1 with
      | none => exact absurd ha hAi
      | some a =>
        rw [takeRound_fst _ a ha]
        show mass (words (((d + v) + c) + (w + w))) (fun key =>
          mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
            afterR (fun vw a b => ackOf echo vw a b) _
              (upd (fun cl : MCell w => (takeRound cl).2) i pool)
              (tryView hash attack k a (look (none, none) i pool).2 key masks) key
              (theirKey hash attack k a (look (none, none) i pool).2 key masks))) = 0
        refine Eq.trans (mass_congr (g := fun _ =>
          mass (tapes (words (((d + v) + c) + (w + w))) m) (fun _ => 0)) _ (fun key =>
            mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · have hacc : (tryView hash attack k a (look (none, none) i pool).2 key masks).2.2 = true →
              (look (none, none) i pool).2 ≠ none := by
            intro hv hn
            rw [hn] at hv
            cases hv
          generalize tryView hash attack k a (look (none, none) i pool).2 key masks = vw at hacc ⊢
          generalize theirKey hash attack k a (look (none, none) i pool).2 key masks = z
          unfold afterR
          refine no_slip hash h dir k (next vw _) _ _ _ _ _
            (fitS_attempt s mm pool i fit sp vw.2.2 (ackOf echo vw (outOf key) (outOf z)) _ ?_
              hacc key z) ?_
          · intro hmv
            by_cases hs : (echo vw (replyOf vw (outOf z))).isSome = true
            · rw [ite_eq_left hs] at hmv
              exact Option.some.inj hmv
            · rw [ite_eq_right hs] at hmv
              cases hmv
          · show (g.slip || (vw.2.2 && !bobHas s i)) = false
            rw [gs]
            cases hv : vw.2.2
            · rfl
            · have hb : bobHas s i = true :=
                decide_eq_true ((fit.2.2.2.2.1 i).mpr (hacc hv))
              rw [hb]
              rfl
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]
    · rw [realX_round, modifyAt_snd,
        modifyAt_fst takeRound (none, none) (none, none) rfl (deadIx s.alice.masks) pool]
      have hd : (look (none, none) (deadIx s.alice.masks) pool).1 = none := by
        cases deadIx_spec s.alice.masks with
        | inl hu => exact fit.2.2.2.1 _ hu
        | inr hl =>
          rw [look_ge (none, none) _ pool (by rw [hl, fit.1]; exact Nat.le_refl _)]
      rw [takeRound_none _ hd,
        upd_keep (none, none) (fun cl : MCell w => (takeRound cl).2) _ pool
          (by rw [takeRound_none _ hd]) rfl]
      show roundSize (((d + v) + c) + (w + w)) m *
        realX hash (acompile h dir slipW s mm g st idle) k pool = 0
      rw [no_slip hash h dir k idle s mm g st pool fit gs, Nat.mul_zero]
  | _, .confirm i next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    cases hm : memoFind i mm with
    | none => exact no_slip hash h dir k (next false) s mm g st pool fit gs
    | some ok =>
      exact no_slip hash h dir k (next _) _ mm _ st pool (fitS_confirm s mm pool i ok fit hm) gs
  | _, .restartA next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    exact no_slip hash h dir k next _ mm g st pool (fitS_restartA s mm pool fit) gs
  | _, .restartB next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    exact no_slip hash h dir k next _ mm g st pool fit gs
  | _, .solo i key tg next, s, mm, g, st, pool, fit, gs => by
    rw [acompile, realX_solo, modifyAt_snd]
    refine trySolo_at _ _ _ key tg _ _ ?_ ?_
    · show (if g.slip = true then 1 else 0) * _ = 0
      rw [gs]
      exact Nat.zero_mul _
    · show roundSize (((d + v) + c) + (w + w)) m *
        realX hash (acompile h dir slipW (step s (.stray i)) mm g st next) k
          (upd (fun cl : MCell w => (takeSolo cl).2) i pool) = 0
      rw [no_slip hash h dir k next _ mm g st _ (fitS_stray s mm pool i fit) gs, Nat.mul_zero]

end NoSlip

/-! ## From the start of the game -/

section Sums

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

theorem common_append : ∀ (a b : List (MCell w)), Common a → Common b → Common (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, common_append a b ha.2 hb⟩

/-- A sum over the initial stock of `p` shared masks is zero if the count is zero on every
stock of `p` shared masks. -/
theorem start_all (F : List (MCell w) → Nat) : ∀ (p : Nat) (pre : List (MCell w)), Common pre →
    (∀ pool, Common pool → pool.length = pre.length + p → F pool = 0) →
    cellsSum (mconc w) (start p) (fun cells => F (pre ++ cells)) = 0
  | 0, pre, okp, hz => by
    show F (pre ++ []) = 0
    rw [List.append_nil]
    exact hz pre okp rfl
  | p+1, pre, okp, hz => by
    show mass ((words w).map fun x => (some x, some x)) (fun cell =>
      cellsSum (mconc w) (start p) (fun cells => F (pre ++ cell :: cells))) = 0
    rw [mass_map]
    have each : ∀ x : BitVec w,
        cellsSum (mconc w) (start p) (fun cells => F (pre ++ (some x, some x) :: cells)) = 0 := by
      intro x
      have e : ∀ cells : List (MCell w),
          F (pre ++ (some x, some x) :: cells) = F ((pre ++ [(some x, some x)]) ++ cells) := by
        intro cells
        rw [List.append_assoc]
        rfl
      rw [Confirm.Loss.cellsSum_congr _ _ e]
      refine start_all F p (pre ++ [(some x, some x)])
        (common_append _ _ okp ⟨⟨x, rfl⟩, trivial⟩) ?_
      intro pool okc hl
      refine hz pool okc ?_
      rw [hl, List.length_append]
      show pre.length + 1 + p = pre.length + (p + 1)
      omega
    rw [mass_congr _ each, mass_const, Nat.mul_zero]

/-- Correspondence of the ledger and the stock of masks from the start of the game. For uniform
round hash keys and `p` initial shared masks, there is no variant in which the device ledger
diverged from the game's stock of masks (the three cases of divergence are listed in
`no_slip`). Holds for any adversary strategy, any data hash and any direction of the pieces. -/
theorem no_slip_sum (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (p : Nat) {r : Nat} (plan : APlan d v w c m r) :
    realSum keys hash (start p) (watch h dir slipW p plan) = 0 := by
  unfold realSum
  have each : ∀ k : K, cellsSum (mconc w) (start p) (fun pool =>
      realX hash (watch h dir slipW p plan) k pool) = 0 := by
    intro k
    refine start_all (fun pool => realX hash (watch h dir slipW p plan) k pool) p [] trivial ?_
    intro pool ok hl
    have hp : pool.length = p := by
      rw [hl]
      exact Nat.zero_add p
    subst hp
    exact no_slip hash h dir k plan (init pool.length) [] Watch.start State.start pool
      (fitS_init pool ok) rfl
  rw [mass_congr _ each, mass_const, Nat.mul_zero]

theorem common_poolOf : ∀ {p : Nat} (t : Tape (BitVec w) p),
    Common (poolOf t) ∧ (poolOf t).length = p
  | _, .nil => ⟨trivial, rfl⟩
  | _, .cons a t => ⟨⟨⟨a, rfl⟩, (common_poolOf t).1⟩, congrArg (· + 1) (common_poolOf t).2⟩

/-- The same when the initial secret with `p` masks is obtained through a broker: for
any strategy in the initial session, there is no variant in which the sides' secrets coincided
and the device ledger diverged from the game's stock of masks. The adversary's strategy
depends on the history of the initial session. -/
theorem boot_no_slip (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀) {p : Nat}
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec (w * p)) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (dir : Nat → Bool) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → APlan d v w c m r) :
    Boot.bootW keys₀ hash₀ dec
      (fun hist kd k pad =>
        realX hash (watch (dhash kd) dir slipW p (plan hist)) k (poolOf (Boot.unpack p pad)))
      plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun hist kd k pad => by
    obtain ⟨ok, hl⟩ := common_poolOf (Boot.unpack p pad)
    have z := no_slip hash (dhash kd) dir k (plan hist)
      (init (poolOf (Boot.unpack p pad)).length) [] Watch.start State.start _ (fitS_init _ ok) rfl
    rw [hl] at z
    exact z)

end Sums

/-! ## Key issue and the game's pieces -/

section Data

variable {K : Type} {d v w c m : Nat}

theorem getAt_upd {α : Type} (f : α → α) : ∀ (n k : Nat) (l : List α),
    getAt k (upd f n l) = if k = n then (getAt k l).map f else getAt k l
  | n, k, [] => by
    have e : getAt k ([] : List α) = none := by cases k <;> rfl
    show getAt k ([] : List α) = if k = n then (getAt k ([] : List α)).map f else getAt k []
    rw [e]
    split <;> rfl
  | 0, 0, _ :: _ => rfl
  | 0, k+1, _ :: l => by
    show getAt k l = if k + 1 = 0 then (getAt k l).map f else getAt k l
    rw [ite_eq_right (Nat.succ_ne_zero k)]
  | n+1, 0, a :: l => by
    show some a = if 0 = n + 1 then (some a).map f else some a
    rw [ite_eq_right (fun e => Nat.succ_ne_zero n e.symm)]
  | n+1, k+1, _ :: l => by
    show getAt k (upd f n l) = if k + 1 = n + 1 then (getAt k l).map f else getAt k l
    rw [getAt_upd f n k l]
    by_cases e : k = n
    · rw [ite_eq_left e, ite_eq_left (congrArg (· + 1) e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e (Nat.succ.inj e'))]

theorem aliceHas_spec (dir : Nat → Bool) (tries : List Nat) (n : Nat) (cells : List (Cell d v)) :
    aliceHas dir tries n cells = true ↔
      ∃ i cell, getAt n tries = some i ∧ getAt n cells = some cell ∧
        (aliceSide (dir i) cell).isSome = true := by
  unfold aliceHas
  cases ht : getAt n tries with
  | none => exact ⟨fun e => (nomatch e), fun ⟨_, _, e, _⟩ => (nomatch e)⟩
  | some i =>
    cases hc : getAt n cells with
    | none => exact ⟨fun e => (nomatch e), fun ⟨_, _, _, e, _⟩ => (nomatch e)⟩
    | some cell =>
      constructor
      · intro e
        exact ⟨i, cell, rfl, rfl, e⟩
      · intro ⟨i', cell', e1, e2, e3⟩
        cases e1
        cases e2
        exact e3

theorem aliceSide_new (toBob acc : Bool) (ca cb : BitVec (d + v)) :
    aliceSide toBob (newChunk toBob true acc ca cb) = some ca := by
  cases toBob <;> rfl

theorem sendCell_rcv (h : BitVec d → BitVec v) (x : BitVec d) (cell : Cell d v) :
    (sendCell h x cell).2.rcv = cell.rcv := by
  unfold sendCell
  cases cell.snd <;> rfl

theorem checkCell_snd (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v) :
    (checkCell h p cell).2.snd = cell.snd := by
  unfold checkCell
  cases cell.rcv <;> rfl

/-- Pending attempts fit the game's pieces: the mask of each is consumed, and the place of its
piece exists; if the assigned string coincides with Alice's string and the piece's key is
still waiting, Alice of the game has the piece. -/
def PendD (dir : Nat → Bool) (masks : List Slot) (keys : List Hold) (tries : List Nat)
    (mm : Memo) (cells : List (Cell d v)) : List Pend → Prop
  | [] => True
  | e :: l => look Slot.off e.mask masks = .used ∧ e.chunk < keys.length ∧
      (memoFind e.mask mm = some true → look Hold.off e.chunk keys = .wait →
        aliceHas dir tries e.chunk cells = true) ∧
      PendD dir masks keys tries mm cells l

/-- The ledger fits the game's pieces: the lists have the same length, and pending attempts
fit the pieces. -/
def FitD (dir : Nat → Bool) (s : Sys) (mm : Memo) (cells : List (Cell d v)) : Prop :=
  s.alice.keys.length = cells.length ∧ s.tries.length = cells.length ∧
    PendD dir s.alice.masks s.alice.keys s.tries mm cells s.alice.pend

theorem fitD_init (dir : Nat → Bool) (p : Nat) : FitD (d := d) (v := v) dir (init p) [] [] :=
  ⟨rfl, rfl, trivial⟩

theorem pendD_mono (dir : Nat → Bool) (masks masks' : List Slot) (keys keys' : List Hold)
    (tries tries' : List Nat) (mm : Memo) (cells cells' : List (Cell d v))
    (hl : keys.length ≤ keys'.length)
    (hu : ∀ j, look Slot.off j masks = .used → look Slot.off j masks' = .used)
    (hw : ∀ n, n < keys.length → look Hold.off n keys' = .wait →
      look Hold.off n keys = .wait ∧
        (aliceHas dir tries n cells = true → aliceHas dir tries' n cells' = true)) :
    ∀ l : List Pend, PendD dir masks keys tries mm cells l →
      PendD dir masks' keys' tries' mm cells' l
  | [], _ => trivial
  | _ :: l, h =>
    ⟨hu _ h.1, Nat.lt_of_lt_of_le h.2.1 hl,
      fun hm hx => (hw _ h.2.1 hx).2 (h.2.2.1 hm (hw _ h.2.1 hx).1),
      pendD_mono dir masks masks' keys keys' tries tries' mm cells cells' hl hu hw l h.2.2.2⟩

theorem pendD_drop (dir : Nat → Bool) (masks : List Slot) (keys : List Hold) (tries : List Nat)
    (mm : Memo) (cells : List (Cell d v)) (i : Nat) :
    ∀ l : List Pend, PendD dir masks keys tries mm cells l →
      PendD dir masks keys tries mm cells (dropP i l)
  | [], _ => trivial
  | e :: l, h => by
    show PendD dir masks keys tries mm cells (if e.mask = i then dropP i l else e :: dropP i l)
    split
    · exact pendD_drop dir masks keys tries mm cells i l h.2.2.2
    · exact ⟨h.1, h.2.1, h.2.2.1, pendD_drop dir masks keys tries mm cells i l h.2.2.2⟩

theorem pendD_find (dir : Nat → Bool) (masks : List Slot) (keys : List Hold) (tries : List Nat)
    (mm : Memo) (cells : List (Cell d v)) (i : Nat) :
    ∀ (l : List Pend) (e : Pend), PendD dir masks keys tries mm cells l → findP i l = some e →
      memoFind i mm = some true → look Hold.off e.chunk keys = .wait →
        aliceHas dir tries e.chunk cells = true
  | [], _, _, h => nomatch h
  | q :: l, e, ok, h => by
    have h2 : (if q.mask = i then some q else findP i l) = some e := h
    by_cases eq : q.mask = i
    · rw [ite_eq_left eq] at h2
      have e' : q = e := Option.some.inj h2
      subst e'
      exact fun hm => ok.2.2.1 (eq ▸ hm)
    · rw [ite_eq_right eq] at h2
      exact pendD_find dir masks keys tries mm cells i l e ok.2.2.2 h2

theorem pendD_memo (dir : Nat → Bool) (masks : List Slot) (keys : List Hold) (tries : List Nat)
    (mm : Memo) (cells : List (Cell d v)) (i : Nat) (mv : Option Bool)
    (sp : look Slot.off i masks = .spare) :
    ∀ l : List Pend, PendD dir masks keys tries mm cells l →
      PendD dir masks keys tries ((i, mv) :: mm) cells l
  | [], _ => trivial
  | e :: l, h => by
    refine ⟨h.1, h.2.1, fun hm => h.2.2.1 ?_,
      pendD_memo dir masks keys tries mm cells i mv sp l h.2.2.2⟩
    have ne : ¬ i = e.mask := by
      intro e'
      have hu := h.1
      rw [← e', sp] at hu
      cases hu
    have hm2 : (if i = e.mask then mv else memoFind e.mask mm) = some true := hm
    rw [ite_eq_right ne] at hm2
    exact hm2

theorem issue_ne_wait (x : Hold) : issue x ≠ .wait := by
  cases x <;> exact fun e => (nomatch e)

theorem lapseK_ne_wait (x : Hold) : lapseK x ≠ .wait := by
  cases x <;> exact fun e => (nomatch e)

/-- A sending under piece `n` that the translation did not skip does not take from Alice a
piece whose key is still waiting: the sender under such a piece is Bob. -/
theorem fitD_send (h : BitVec d → BitVec v) (dir : Nat → Bool) (s : Sys) (mm : Memo)
    (cells : List (Cell d v)) (n : Nat) (x : BitVec d) (fit : FitD dir s mm cells)
    (open_ : ¬ (!holdsA s n && aliceSends dir s n) = true) :
    FitD dir s mm (modifyAt (sendCell h x) (0, 0) n cells).2 := by
  obtain ⟨lk, lt, hp⟩ := fit
  rw [modifyAt_snd]
  refine ⟨by rw [upd_length]; exact lk, by rw [upd_length]; exact lt, ?_⟩
  refine pendD_mono dir _ _ _ _ _ _ mm cells _ (Nat.le_refl _) (fun _ x => x) ?_ _ hp
  intro n' _ hw
  refine ⟨hw, fun has => ?_⟩
  obtain ⟨i, cell, e1, e2, e3⟩ := (aliceHas_spec dir s.tries n' cells).mp has
  refine (aliceHas_spec dir s.tries n' _).mpr ?_
  by_cases e : n' = n
  · subst e
    refine ⟨i, (sendCell h x cell).2, e1, ?_, ?_⟩
    · rw [getAt_upd, ite_eq_left rfl, e2]
      rfl
    · have hh : holdsA s n' = false := by
        show decide (look Hold.off n' s.alice.keys = .held) = false
        rw [hw]
        rfl
      have hs : aliceSends dir s n' = false := by
        cases hx : aliceSends dir s n'
        · rfl
        · rw [hh, hx] at open_
          exact absurd rfl open_
      have hd : dir i = false := by
        have hs2 : (match getAt n' s.tries with
          | some i => dir i
          | none => false) = false := hs
        rw [e1] at hs2
        exact hs2
      rw [hd] at e3 ⊢
      show ((sendCell h x cell).2.rcv).isSome = true
      rw [sendCell_rcv]
      exact e3
  · refine ⟨i, cell, e1, ?_, e3⟩
    rw [getAt_upd, ite_eq_right e]
    exact e2

/-- A check under piece `n` that the translation did not skip does not take from Alice a piece
whose key is still waiting: the receiver under such a piece is Bob. -/
theorem fitD_check (h : BitVec d → BitVec v) (dir : Nat → Bool) (s : Sys) (mm : Memo)
    (cells : List (Cell d v)) (n : Nat) (p : Packet d v) (fit : FitD dir s mm cells)
    (open_ : ¬ (!holdsA s n && aliceChecks dir s n) = true) :
    FitD dir s mm (modifyAt (checkCell h p) (false, false) n cells).2 := by
  obtain ⟨lk, lt, hp⟩ := fit
  rw [modifyAt_snd]
  refine ⟨by rw [upd_length]; exact lk, by rw [upd_length]; exact lt, ?_⟩
  refine pendD_mono dir _ _ _ _ _ _ mm cells _ (Nat.le_refl _) (fun _ x => x) ?_ _ hp
  intro n' _ hw
  refine ⟨hw, fun has => ?_⟩
  obtain ⟨i, cell, e1, e2, e3⟩ := (aliceHas_spec dir s.tries n' cells).mp has
  refine (aliceHas_spec dir s.tries n' _).mpr ?_
  by_cases e : n' = n
  · subst e
    refine ⟨i, (checkCell h p cell).2, e1, ?_, ?_⟩
    · rw [getAt_upd, ite_eq_left rfl, e2]
      rfl
    · have hh : holdsA s n' = false := by
        show decide (look Hold.off n' s.alice.keys = .held) = false
        rw [hw]
        rfl
      have hs : aliceChecks dir s n' = false := by
        cases hx : aliceChecks dir s n'
        · rfl
        · rw [hh, hx] at open_
          exact absurd rfl open_
      have hd : dir i = true := by
        have hs2 : (match getAt n' s.tries with
          | some i => !dir i
          | none => false) = false := hs
        rw [e1] at hs2
        have hs3 : (!dir i) = false := hs2
        cases hx : dir i
        · rw [hx] at hs3
          cases hs3
        · rfl
      rw [hd] at e3 ⊢
      show ((checkCell h p cell).2.snd).isSome = true
      rw [checkCell_snd]
      exact e3
  · refine ⟨i, cell, e1, ?_, e3⟩
    rw [getAt_upd, ite_eq_right e]
    exact e2

/-- Transition "attempt" for pieces: a new piece appears at Alice of the game exactly when the
assigned string matched her string. -/
theorem fitD_attempt (dir : Nat → Bool) (s : Sys) (mm : Memo) (cells : List (Cell d v))
    (i : Nat) (fit : FitD dir s mm cells) (sp : look Slot.off i s.alice.masks = .spare)
    (acc ak : Bool) (mv : Option Bool) (hm : mv = some true → ak = true)
    (ca cb : BitVec (d + v)) :
    FitD dir (step s (.attempt i acc)) ((i, mv) :: mm)
      (cells ++ [newChunk (dir i) ak acc ca cb]) := by
  obtain ⟨lk, lt, hp⟩ := fit
  have ilt : i < s.alice.masks.length :=
    look_lt Slot.off i _ (by rw [sp]; exact fun e => (nomatch e))
  rw [step_attempt, ite_eq_left sp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (s.alice.keys ++ [Hold.wait]).length = (cells ++ [newChunk (dir i) ak acc ca cb]).length
    rw [List.length_append, List.length_append, lk]
    rfl
  · show (s.tries ++ [i]).length = (cells ++ [newChunk (dir i) ak acc ca cb]).length
    rw [List.length_append, List.length_append, lt]
    rfl
  · show look Slot.off i (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) = .used
    rw [look_append Slot.off i _ _ (by rw [upd_length]; exact ilt), look_upd Slot.off burn rfl,
      ite_eq_left rfl, sp]
    rfl
  · show s.alice.keys.length < (s.alice.keys ++ [Hold.wait]).length
    rw [List.length_append]
    exact Nat.lt_succ_self _
  · intro hmv _
    have hmv2 : (if i = i then mv else memoFind i mm) = some true := hmv
    rw [ite_eq_left rfl] at hmv2
    have hak : ak = true := hm hmv2
    subst hak
    refine (aliceHas_spec dir (s.tries ++ [i]) s.alice.keys.length _).mpr
      ⟨i, newChunk (dir i) true acc ca cb, ?_, ?_, ?_⟩
    · rw [lk, ← lt]
      exact getAt_end s.tries i
    · rw [lk]
      exact getAt_end cells _
    · rw [aliceSide_new]
      rfl
  · refine pendD_mono dir s.alice.masks _ s.alice.keys _ s.tries _ _ cells _ ?_ ?_ ?_ _
      (pendD_memo dir _ _ _ mm cells i mv sp _ hp)
    · rw [List.length_append]
      exact Nat.le_add_right _ _
    · intro j hj
      have jlt : j < s.alice.masks.length :=
        look_lt Slot.off j _ (by rw [hj]; exact fun e => (nomatch e))
      rw [look_append Slot.off j _ _ (by rw [upd_length]; exact jlt), look_upd Slot.off burn rfl,
        hj]
      split <;> rfl
    · intro n nlt hw
      rw [look_append Hold.off n _ _ nlt] at hw
      refine ⟨hw, fun has => ?_⟩
      obtain ⟨i', cell, e1, e2, e3⟩ := (aliceHas_spec dir s.tries n cells).mp has
      exact (aliceHas_spec dir _ n _).mpr
        ⟨i', cell, getAt_left n _ _ _ e1, getAt_left n _ _ _ e2, e3⟩

/-- Transition "answer" for pieces. -/
theorem fitD_confirm (dir : Nat → Bool) (s : Sys) (mm : Memo) (cells : List (Cell d v))
    (i : Nat) (ok : Bool) (fit : FitD dir s mm cells) :
    FitD dir (step s (.confirm i ok)) mm cells := by
  obtain ⟨lk, lt, hp⟩ := fit
  rw [step_confirm]
  cases hf : findP i s.alice.pend with
  | none => exact ⟨lk, lt, hp⟩
  | some e =>
    cases ok with
    | false =>
      show FitD dir ⟨⟨upd lapse (e.born + 1) (upd lapse e.born s.alice.masks),
        upd lapseK e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩ mm cells
      refine ⟨?_, lt, ?_⟩
      · show (upd lapseK e.chunk s.alice.keys).length = cells.length
        rw [upd_length]
        exact lk
      · refine pendD_drop dir _ _ _ mm cells i _
          (pendD_mono dir s.alice.masks _ s.alice.keys _ s.tries _ mm cells cells ?_ ?_ ?_ _ hp)
        · rw [upd_length]
          exact Nat.le_refl _
        · intro j hj
          rw [look_upd_pair Slot.off lapse rfl, hj]
          split <;> rfl
        · intro n _ hw
          rw [look_upd Hold.off lapseK rfl] at hw
          by_cases c : n = e.chunk
          · rw [ite_eq_left c] at hw
            exact absurd hw (lapseK_ne_wait _)
          · rw [ite_eq_right c] at hw
            exact ⟨hw, fun x => x⟩
    | true =>
      show FitD dir ⟨⟨upd grant (e.born + 1) (upd grant e.born s.alice.masks),
        upd issue e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩ mm cells
      refine ⟨?_, lt, ?_⟩
      · show (upd issue e.chunk s.alice.keys).length = cells.length
        rw [upd_length]
        exact lk
      · refine pendD_drop dir _ _ _ mm cells i _
          (pendD_mono dir s.alice.masks _ s.alice.keys _ s.tries _ mm cells cells ?_ ?_ ?_ _ hp)
        · rw [upd_length]
          exact Nat.le_refl _
        · intro j hj
          rw [look_upd_pair Slot.off grant rfl, hj]
          split <;> rfl
        · intro n _ hw
          rw [look_upd Hold.off issue rfl] at hw
          by_cases c : n = e.chunk
          · rw [ite_eq_left c] at hw
            exact absurd hw (issue_ne_wait _)
          · rw [ite_eq_right c] at hw
            exact ⟨hw, fun x => x⟩

/-- Key issue and the game's pieces. If at the start the ledger fits the game's pieces
(`FitD`), then there is no variant in which Alice issued the key of a piece and the game does
not have that piece at her at that moment. In other words, at the moment of key issue the
piece is really present at Alice of the game. This theorem says nothing about Bob's side: that
Bob does not have the piece is marked only by `wrong`, and only for an attempt that Bob
rejected. Holds for any hash key, stock of masks and strategy. -/
theorem no_gap (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (k : K) :
    ∀ {r : Nat} (plan : APlan d v w c m r) (s : Sys) (mm : Memo) (g : Watch)
      (st : State d v w c m) (pool : List (MCell w)), FitD dir s mm st.cells → g.gap = false →
      realX hash (acompile h dir gapW s mm g st plan) k pool = 0
  | r, .done, s, mm, g, st, pool, _, gs => by
    rw [acompile, realX_leaf]
    show (if g.gap = true then 1 else 0) * _ = 0
    rw [gs]
    exact Nat.zero_mul _
  | _, .send n x next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · exact no_gap hash h dir k (next (0, 0)) s mm g st pool fit gs
    · rename_i op
      exact no_gap hash h dir k (next _) s mm g _ pool (fitD_send h dir s mm st.cells n x fit op) gs
  | _, .deliver n p next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · exact no_gap hash h dir k (next false) s mm g st pool fit gs
    · rename_i op
      exact no_gap hash h dir k (next _) s mm g _ pool
        (fitD_check h dir s mm st.cells n p fit op) gs
  | _, .attempt i attack echo next idle, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    split
    · rename_i sp
      rw [realX_round]
      refine tryRound_zero _ _ hash attack k _ _ (fun rs vw y z => ?_) (fun rs => ?_)
      · unfold afterR
        refine no_gap hash h dir k (next vw _) _ _ _ _ _
          (fitD_attempt dir s mm st.cells i fit sp vw.2.2 (ackOf echo vw (outOf y) (outOf z)) _ ?_
            (chunkOf (outOf y)) (chunkOf (outOf z))) gs
        intro hmv
        by_cases hs : (echo vw (replyOf vw (outOf z))).isSome = true
        · rw [ite_eq_left hs] at hmv
          exact Option.some.inj hmv
        · rw [ite_eq_right hs] at hmv
          cases hmv
      · rw [no_gap hash h dir k idle s mm g.slipped st rs fit gs, Nat.mul_zero]
    · rw [realX_round]
      refine tryRound_zero _ _ hash attack k _ _ (fun rs vw y z => ?_) (fun rs => ?_)
      · show realX hash (.leaf (gapW s g.slipped _)) k _ = 0
        rw [realX_leaf]
        show (if g.gap = true then 1 else 0) * _ = 0
        rw [gs]
        exact Nat.zero_mul _
      · rw [no_gap hash h dir k idle s mm g st rs fit gs, Nat.mul_zero]
  | _, .confirm i next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    cases hm : memoFind i mm with
    | none => exact no_gap hash h dir k (next false) s mm g st pool fit gs
    | some ok =>
      refine no_gap hash h dir k (next _) _ mm _ st pool (fitD_confirm dir s mm st.cells i ok fit)
        ?_
      show (g.gap || (match issued s (.confirm i ok) with
        | some n => !aliceHas dir s.tries n st.cells
        | none => false)) = false
      rw [gs]
      cases hi : issued s (.confirm i ok) with
      | none => rfl
      | some n =>
        obtain ⟨j, e, e1, e2, e3, e4⟩ := (issue_rule s _ n).mp hi
        have ej : i = j ∧ ok = true := by
          cases e1
          exact ⟨rfl, rfl⟩
        obtain ⟨ej1, ej2⟩ := ej
        subst ej1
        subst ej2
        subst e3
        have has := pendD_find dir _ _ _ mm st.cells i _ e fit.2.2 e2 hm e4
        show (false || !aliceHas dir s.tries e.chunk st.cells) = false
        rw [has]
        rfl
  | _, .restartA next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    refine no_gap hash h dir k next _ mm g st pool ⟨?_, fit.2.1, trivial⟩ gs
    show (s.alice.keys.map lapseK).length = st.cells.length
    rw [List.length_map]
    exact fit.1
  | _, .restartB next, s, mm, g, st, pool, fit, gs => by
    rw [acompile]
    exact no_gap hash h dir k next _ mm g st pool fit gs
  | _, .solo i key tg next, s, mm, g, st, pool, fit, gs => by
    rw [acompile, realX_solo]
    refine trySolo_zero _ _ _ key tg _ _ ?_ (fun rs => ?_)
    · show (if g.gap = true then 1 else 0) * _ = 0
      rw [gs]
      exact Nat.zero_mul _
    · rw [no_gap hash h dir k next (step s (.stray i)) mm g st rs fit gs, Nat.mul_zero]

/-- The same from the start of the game, summed over the round hash keys and the stock of `p`
shared masks: there is no variant in which Alice issued the key of a piece that she does not
have in the game. The theorem `no_gap` itself holds for any stock. -/
theorem no_gap_sum (keys : List K)
    (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w) (h : BitVec d → BitVec v)
    (dir : Nat → Bool) (p : Nat) {r : Nat} (plan : APlan d v w c m r) :
    realSum keys hash (start p) (watch h dir gapW p plan) = 0 := by
  unfold realSum
  have each : ∀ k : K, cellsSum (mconc w) (start p) (fun pool =>
      realX hash (watch h dir gapW p plan) k pool) = 0 := fun k =>
    (Confirm.Loss.cellsSum_congr _ _ (fun pool =>
      no_gap hash h dir k plan (init p) [] Watch.start State.start pool (fitD_init dir p)
        rfl)).trans
      (by rw [Confirm.Loss.cellsSum_const, Nat.mul_zero])
  rw [mass_congr _ each, mass_const, Nat.mul_zero]

end Data

/-! ## Examples -/

/-- Example: the attempt is corrupted, Bob is silent; the adversary assigned the string `0`
but never delivered it. -/
def demoNoAnswer : APlan 0 0 1 1 0 1 :=
  .attempt 0 (tagShift (.cons false .nil) 1) (fun _ _ => some 0) (fun _ _ => .done) .done

/-- Example: one attempt without interference under the mask at place 1. -/
def demoTryOne : APlan 0 0 1 1 0 1 :=
  .attempt 1 (tagShift (.cons false .nil) 0) (fun _ rp => rp) (fun _ _ => .done) .done

/-- The definitions are non-empty, and the observer is not blind.

An actual false issue and a string match are different events. In the experiment
`Resume.demoLate` the answer is delivered, and Alice issues the key of a rejected attempt in
64 variants out of 128. In the experiment `demoNoAnswer` the string matches in the same 64
variants, but the answer is not delivered, and the key is issued in none.

The divergence mark fires when the ledger does not fit the stock. A ledger for two masks with
a stock of one: the attempt under place 1 is possible by the ledger but does not happen in
the game — a divergence in all 128 variants. A ledger for one mask with a stock of two: the
attempt under place `deadIx` happens in the game — a divergence in all 256 variants. When the
ledger fits the stock, there is no divergence in any. -/
theorem demoWatch_counts :
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (watch (fun x => x) (fun _ => true) wrongW 1 demoLate) = 64 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (watch (fun x => x) (fun _ => true) wrongW 1 demoNoAnswer) = 0 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (compile (fun x => x) (fun _ => true) falseAckV State.start
        (play (fun _ => true) 1 demoNoAnswer)) = 64 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 1)
      (acompile (fun x => x) (fun _ => true) slipW (init 2) [] Watch.start State.start
        demoTryOne) = 128 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 2)
      (acompile (fun x => x) (fun _ => true) slipW (init 1) [] Watch.start State.start
        demoTryOne) = 256 ∧
    realSum (WC.matrixKeys 1 (((0 + 0) + 1) + (1 + 1))) bitHash (start 2)
      (watch (fun x => x) (fun _ => true) slipW 2 demoTryOne) = 0 := by
  decide


end Fidelity
end Retry
