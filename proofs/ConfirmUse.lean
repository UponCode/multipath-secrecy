import Confirmation

set_option autoImplicit false

/-!
# Data when Bob's reply is under the adversary's control

`Confirmation.lean` allows Bob's reply to be replaced and proves the guarantees for the key. Here
the same guarantees are proved for data (T10). The difference from `KeyUse.lean`: after a session
with confirmation Bob may hold more key pieces than Alice, because the adversary can always stop
Alice earlier.

Rules of the data phase. Key pieces are matched by round number: in Alice's slots Bob takes the
piece of the same round, and he does not use his extra pieces in those slots. After Alice's slots
the adversary may hand Bob one packet for each extra piece; an accepted packet counts as a
forgery.

## What is proved

* `confirm_key_use_bound`, `confirm_key_use_indist`: transfer of any bound proved for an ideal key
  with extra pieces at Bob to the key grown by a session with confirmation.
* `confirm_data_forgery_bound`, `confirm_data_secrecy`: authenticity and secrecy of the data
  (T10).
* `ideal_forgedC`, `ideal_viewsC_secrecy`, `inject_bound`, `verify_count`: the same properties on
  the ideal key.
* `honest_confirm_use`, `honest_pair_zero`: without interference Bob receives all texts;
  `boot_honest_confirm_use`: the same after an initial session with a broker.
* `bob_not_shorter`: Bob never has fewer key pieces than Alice.
* `boot_confirm_wrong_text_bound`, `boot_confirm_data_secrecy`, `matrix_confirm_use`,
  `matrix_whole_system`: the whole pipeline: the broker only at the start, Bob's reply under
  the adversary's control, data.
* `misaligned_replay`, `inject_one_exact`: boundaries of the assumptions.
* `oldTest_profile`, `shape`, `profile`, `tape_profile`, `mass_tapes_drop`, `mass_tapes_append`:
  the machinery of the transfer.

## Assumptions

What is assumed and where it is recorded:
* Session: everything that `Confirmation.lean` assumes.
* Data: everything that `KeyUse.lean` assumes, except equality of the piece lists. The whole
  session runs first, then the data; in a slot Bob receives exactly one packet; the adversary
  chooses the messages from the session history and from the course of the data phase; the hash
  key of the data tag is a separate part of the shared secret.
* Key pieces are matched by round number (`shared`). In the model this is fixed by the
  definition: the adversary cannot direct Alice's packet to a piece of another round.
* Packets for the extra pieces come after Alice's slots, one per piece, from the last round to
  the first (`injectForged`). In these slots Alice sends nothing. For the adversary to inject
  nothing, its strategy must end.
* For authenticity: the parameter `bound` of the family of data tag hashes is at least the
  fraction `1 / 2^v` (`dkeys.length ≤ bound * 2^v`); for the matrix hash it is an equality here.
* If Alice continued after a round rejected by Bob, the count stops, as in `Confirmation.lean`.

## What is not here

Reordering and loss of data packets. Data from Bob to Alice. Interleaving of rounds and data.
Attempts to direct Alice's packet to a piece of another round.
-/

namespace Confirm

open WC (Tape tapes words mass tag)
open Counting
open AuthRound (ExactXU bitHash matrix_exact_xu untouched)
open KeyGrowth (outOf padOf joinKey roundSize)
open KeyUse (toList Packet Seen DataPlan sealPacket verify dataViews dataForged relay)

/-! ## Tapes: tail and concatenation -/

/-- Sum over tapes of length `j` from a tail of length `n`: the first `j - n` elements are free. -/
theorem mass_tapes_drop {X : Type} (xs : List X) (n : Nat) :
    ∀ (j : Nat) (F : List X → Nat), n ≤ j →
      mass (tapes xs j) (fun us => F ((toList us).drop (j - n))) =
        xs.length^(j - n) * mass (tapes xs n) (fun ws => F (toList ws)) := by
  intro j
  induction j with
  | zero =>
    intro F h
    have e : n = 0 := by omega
    subst e
    simp
  | succ j ih =>
    intro F h
    by_cases hn : n = j + 1
    · subst hn
      simp
    · have hle : n ≤ j := by omega
      have e : j + 1 - n = (j - n) + 1 := by omega
      rw [mass_tapes, e]
      refine Eq.trans (mass_congr (g := fun _ =>
        xs.length^(j - n) * mass (tapes xs n) (fun ws => F (toList ws))) _ (fun x => ?_)) ?_
      · exact ih F hle
      · rw [mass_const, Nat.pow_succ]
        ac_rfl

/-- A tape of length `a + e` is an independent tape of length `e` and tape of length `a`. -/
theorem mass_tapes_append {X : Type} (xs : List X) (a : Nat) :
    ∀ (e : Nat) (F : List X → Nat),
      mass (tapes xs (a + e)) (fun ws => F (toList ws)) =
        mass (tapes xs e) (fun vs => mass (tapes xs a) (fun us => F (toList vs ++ toList us)))
  | 0, F => by
    rw [mass_tapes_zero]
    rfl
  | e+1, F => by
    show mass (tapes xs ((a + e) + 1)) (fun ws => F (toList ws)) = _
    rw [mass_tapes, mass_tapes]
    apply mass_congr
    intro x
    exact mass_tapes_append xs a e (fun l => F (x :: l))

/-- The first `n` elements of a list, moved onto `acc` in reverse order. -/
def revTake {X : Type} : Nat → List X → List X → List X
  | 0, _, acc => acc
  | _+1, [], acc => acc
  | n+1, x :: xs, acc => revTake n xs (x :: acc)

theorem revTake_eq {X : Type} : ∀ (n : Nat) (xs acc : List X),
    revTake n xs acc = (xs.take n).reverse ++ acc
  | 0, _, _ => by simp [revTake]
  | _+1, [], _ => by simp [revTake]
  | n+1, x :: xs, acc => by
    rw [revTake, revTake_eq n xs (x :: acc)]
    simp

/-- The first `n` elements of a reversed list, reversed back, are its tail. -/
theorem revTake_reverse {X : Type} (n : Nat) (ms : List X) :
    revTake n ms.reverse [] = ms.drop (ms.length - n) := by
  rw [revTake_eq, List.append_nil, List.take_reverse, List.reverse_reverse]

/-- Sum over tapes of length `j` from two tails: of length `a` and of length `a + e`. The longer
tail is a tape of `e` elements prepended to the shorter one. -/
theorem tape_profile {X : Type} (xs : List X) (a e j : Nat) (h : a + e ≤ j)
    (G : List X → List X → Nat) :
    mass (tapes xs j) (fun us =>
        G ((toList us).drop (j - a)) ((toList us).drop (j - (a + e)))) =
      xs.length^(j - (a + e)) * mass (tapes xs e) (fun vs =>
        mass (tapes xs a) (fun us => G (toList us) (toList vs ++ toList us))) := by
  have e1 : ∀ us : Tape X j,
      G ((toList us).drop (j - a)) ((toList us).drop (j - (a + e))) =
        (fun N : List X => G (N.drop e) N) ((toList us).drop (j - (a + e))) := by
    intro us
    show _ = G (((toList us).drop (j - (a + e))).drop e) ((toList us).drop (j - (a + e)))
    rw [List.drop_drop]
    have ar : j - (a + e) + e = j - a := by omega
    rw [ar]
  rw [mass_congr _ e1, mass_tapes_drop xs (a + e) j (fun N => G (N.drop e) N) h,
    mass_tapes_append xs a e (fun N => G (N.drop e) N)]
  congr 1
  apply mass_congr
  intro vs
  apply mass_congr
  intro us
  show G ((toList vs ++ toList us).drop e) (toList vs ++ toList us) = _
  rw [List.drop_left' (Boot.toList_length vs)]


/-! ## The shape of a session and the check profile -/

section Decode

variable {g w c m L : Nat}

/-- The shape of single rounds. Given the strategy, the confirmation randomness and the history of
the earlier model, recorded from the first round to the last, it yields the history of the
session with confirmation and the number of rounds accepted by Bob. The shape does not depend on
the outputs of the parties. -/
def shapeSolo : {r : Nat} → Tape (Coin c m) r → CPlan L c m w r → List (CView L c m w) →
    List (KeyGrowth.View L m w) → Option (List (CView L c m w) × Nat)
  | _, .nil, .done, hN, _ => some (hN, 0)
  | _, .cons _ ρs, .round A next, hN, Hr =>
    match Hr with
    | [] => none
    | v :: Hr' =>
      if v.2.2 then
        (shapeSolo ρs (next (soloView A true)) (soloView A true :: hN) Hr').map
          (fun p => (p.1, p.2 + 1))
      else some (soloView A false :: hN, 0)

/-- The shape of a session with confirmation: the history, the number of rounds accepted by both
parties, and the number of rounds accepted by Bob alone. -/
def shape : {r : Nat} → Tape (Coin c m) r → CPlan L c m w r → List (CView L c m w) →
    List (KeyGrowth.View L m w) → Option (List (CView L c m w) × Nat × Nat)
  | _, .nil, .done, hN, _ => some (hN, 0, 0)
  | _, .cons ρ ρs, .round A next, hN, Hr =>
    match Hr with
    | [] => none
    | v :: Hr' =>
      if v.2.2 then
        if aliceOk A ρ v then
          (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
            (fun p => (p.1, p.2.1 + 1, p.2.2))
        else
          (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
            (fun p => (p.1, 0, p.2 + 1))
      else some (lift A ρ v :: hN, 0, 0)

/-- The value of the check from the shape of single rounds and the list of Bob's outputs. -/
def readSolo (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN Ls : List (BitVec g)) : Option (List (CView L c m w) × Nat) → Bool
  | none => false
  | some (hN, e) => if e ≤ Ls.length then T hN aN (revTake e Ls bN) else false

/-- The value of the check from the shape of a session and the common list of outputs. -/
def readMain (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN Ls : List (BitVec g)) : Option (List (CView L c m w) × Nat × Nat) → Bool
  | none => false
  | some (hN, a, e) =>
    if a + e ≤ Ls.length then T hN (revTake a Ls aN) (revTake (a + e) Ls bN) else false

private theorem readSolo_nil
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (s : Option (List (CView L c m w) × Nat)) :
    readSolo T aN bN [] (s.map (fun p => (p.1, p.2 + 1))) = false := by
  cases s with
  | none => rfl
  | some p => simp [readSolo]

private theorem readSolo_step
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (ob : BitVec g) (Ls : List (BitVec g))
    (s : Option (List (CView L c m w) × Nat)) :
    readSolo T aN bN (ob :: Ls) (s.map (fun p => (p.1, p.2 + 1))) =
      readSolo T aN (ob :: bN) Ls s := by
  cases s with
  | none => rfl
  | some p =>
    obtain ⟨h, e⟩ := p
    show (if e + 1 ≤ Ls.length + 1 then T h aN (revTake e Ls (ob :: bN)) else false) =
      (if e ≤ Ls.length then T h aN (revTake e Ls (ob :: bN)) else false)
    by_cases he : e ≤ Ls.length
    · simp [he]
    · simp [he]

private theorem readMain_nil_both
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (s : Option (List (CView L c m w) × Nat × Nat)) :
    readMain T aN bN [] (s.map (fun p => (p.1, p.2.1 + 1, p.2.2))) = false := by
  cases s with
  | none => rfl
  | some p =>
    obtain ⟨h, a, e⟩ := p
    show (if a + 1 + e ≤ 0 then _ else false) = false
    have ne : ¬ (a + 1 + e ≤ 0) := by omega
    rw [ite_eq_right ne]

private theorem readMain_nil_solo
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (s : Option (List (CView L c m w) × Nat)) :
    readMain T aN bN [] (s.map (fun p => (p.1, 0, p.2 + 1))) = false := by
  cases s with
  | none => rfl
  | some p =>
    obtain ⟨h, e⟩ := p
    show (if 0 + (e + 1) ≤ 0 then _ else false) = false
    have ne : ¬ (0 + (e + 1) ≤ 0) := by omega
    rw [ite_eq_right ne]

private theorem readMain_step_both
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (o : BitVec g) (Ls : List (BitVec g))
    (s : Option (List (CView L c m w) × Nat × Nat)) :
    readMain T aN bN (o :: Ls) (s.map (fun p => (p.1, p.2.1 + 1, p.2.2))) =
      readMain T (o :: aN) (o :: bN) Ls s := by
  cases s with
  | none => rfl
  | some p =>
    obtain ⟨h, a, e⟩ := p
    show (if a + 1 + e ≤ Ls.length + 1 then
        T h (revTake (a + 1) (o :: Ls) aN) (revTake (a + 1 + e) (o :: Ls) bN) else false) =
      (if a + e ≤ Ls.length then
        T h (revTake a Ls (o :: aN)) (revTake (a + e) Ls (o :: bN)) else false)
    rw [Nat.add_right_comm a 1 e]
    by_cases he : a + e ≤ Ls.length
    · simp [he, revTake]
    · simp [he]

private theorem readMain_step_solo
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (aN bN : List (BitVec g)) (o : BitVec g) (Ls : List (BitVec g))
    (s : Option (List (CView L c m w) × Nat)) :
    readMain T aN bN (o :: Ls) (s.map (fun p => (p.1, 0, p.2 + 1))) =
      readSolo T aN (o :: bN) Ls s := by
  cases s with
  | none => rfl
  | some p =>
    obtain ⟨h, e⟩ := p
    show (if 0 + (e + 1) ≤ Ls.length + 1 then
        T h (revTake 0 (o :: Ls) aN) (revTake (0 + (e + 1)) (o :: Ls) bN) else false) =
      (if e ≤ Ls.length then T h aN (revTake e Ls (o :: bN)) else false)
    rw [Nat.zero_add]
    by_cases he : e ≤ Ls.length
    · simp [he, revTake]
    · simp [he]

/-- The check of the earlier model for single rounds is computed from the shape. -/
private theorem decode_solo
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan L c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView L c m w)) (aN bN : List (BitVec g))
      (Hr : List (KeyGrowth.View L m w)) (Ls : List (BitVec g)),
      backSolo T ρs plan hN aN bN Hr Ls = readSolo T aN bN Ls (shapeSolo ρs plan hN Hr) := by
  induction plan with
  | done =>
    intro ρs hN aN bN Hr Ls
    cases ρs
    simp [backSolo, shapeSolo, readSolo, revTake]
  | @round r A next ih =>
    intro ρs hN aN bN Hr Ls
    cases ρs with
    | cons ρ ρs =>
      cases Hr with
      | nil => rfl
      | cons v Hr' =>
        by_cases hv : v.2.2 = true
        · cases Ls with
          | nil =>
            show (if v.2.2 = true then false else T (soloView A false :: hN) aN bN) =
              readSolo T aN bN [] (if v.2.2 = true then
                (shapeSolo ρs (next (soloView A true)) (soloView A true :: hN) Hr').map
                  (fun p => (p.1, p.2 + 1))
                else some (soloView A false :: hN, 0))
            rw [ite_eq_left hv, ite_eq_left hv, readSolo_nil]
          | cons ob Ls' =>
            show (if v.2.2 = true then
                backSolo T ρs (next (soloView A true)) (soloView A true :: hN) aN (ob :: bN)
                  Hr' Ls'
              else T (soloView A false :: hN) aN bN) =
              readSolo T aN bN (ob :: Ls') (if v.2.2 = true then
                (shapeSolo ρs (next (soloView A true)) (soloView A true :: hN) Hr').map
                  (fun p => (p.1, p.2 + 1))
                else some (soloView A false :: hN, 0))
            rw [ite_eq_left hv, ite_eq_left hv, readSolo_step]
            exact ih _ ρs _ aN (ob :: bN) Hr' Ls'
        · have stop : backSolo T (.cons ρ ρs) (.round A next) hN aN bN (v :: Hr') Ls =
              T (soloView A false :: hN) aN bN := by
            cases Ls with
            | nil =>
              show (if v.2.2 = true then false else T (soloView A false :: hN) aN bN) = _
              rw [ite_eq_right hv]
            | cons ob Ls' =>
              show (if v.2.2 = true then _ else T (soloView A false :: hN) aN bN) = _
              rw [ite_eq_right hv]
          rw [stop]
          show _ = readSolo T aN bN Ls (if v.2.2 = true then
            (shapeSolo ρs (next (soloView A true)) (soloView A true :: hN) Hr').map
              (fun p => (p.1, p.2 + 1))
            else some (soloView A false :: hN, 0))
          rw [ite_eq_right hv]
          simp [readSolo, revTake]

/-- The check of the earlier model for a session with confirmation on equal lists of outputs is
computed from the shape. -/
private theorem decode_main
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan L c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView L c m w)) (aN bN : List (BitVec g))
      (Hr : List (KeyGrowth.View L m w)) (Ls : List (BitVec g)),
      backT T ρs plan hN aN bN Hr Ls Ls = readMain T aN bN Ls (shape ρs plan hN Hr) := by
  induction plan with
  | done =>
    intro ρs hN aN bN Hr Ls
    cases ρs
    simp [backT, shape, readMain, revTake]
  | @round r A next ih =>
    intro ρs hN aN bN Hr Ls
    cases ρs with
    | cons ρ ρs =>
      cases Hr with
      | nil => rfl
      | cons v Hr' =>
        by_cases hv : v.2.2 = true
        · by_cases ok : aliceOk A ρ v = true
          · cases Ls with
            | nil =>
              show (if v.2.2 = true then false else T (lift A ρ v :: hN) aN bN) =
                readMain T aN bN [] (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, p.2.1 + 1, p.2.2))
                  else
                    (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, 0, p.2 + 1))
                  else some (lift A ρ v :: hN, 0, 0))
              rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left ok, readMain_nil_both]
            | cons o Ls' =>
              show (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    backT T ρs (next (lift A ρ v)) (lift A ρ v :: hN) (o :: aN) (o :: bN)
                      Hr' Ls' Ls'
                  else
                    backSolo T ρs (next (lift A ρ v)) (lift A ρ v :: hN) aN (o :: bN) Hr' Ls'
                else T (lift A ρ v :: hN) aN bN) =
                readMain T aN bN (o :: Ls') (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, p.2.1 + 1, p.2.2))
                  else
                    (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, 0, p.2 + 1))
                  else some (lift A ρ v :: hN, 0, 0))
              rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left ok, ite_eq_left ok,
                readMain_step_both]
              exact ih _ ρs _ (o :: aN) (o :: bN) Hr' Ls'
          · cases Ls with
            | nil =>
              show (if v.2.2 = true then false else T (lift A ρ v :: hN) aN bN) =
                readMain T aN bN [] (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, p.2.1 + 1, p.2.2))
                  else
                    (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, 0, p.2 + 1))
                  else some (lift A ρ v :: hN, 0, 0))
              rw [ite_eq_left hv, ite_eq_left hv, ite_eq_right ok, readMain_nil_solo]
            | cons o Ls' =>
              show (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    backT T ρs (next (lift A ρ v)) (lift A ρ v :: hN) (o :: aN) (o :: bN)
                      Hr' Ls' Ls'
                  else
                    backSolo T ρs (next (lift A ρ v)) (lift A ρ v :: hN) aN (o :: bN) Hr' Ls'
                else T (lift A ρ v :: hN) aN bN) =
                readMain T aN bN (o :: Ls') (if v.2.2 = true then
                  if aliceOk A ρ v = true then
                    (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, p.2.1 + 1, p.2.2))
                  else
                    (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                      (fun p => (p.1, 0, p.2 + 1))
                  else some (lift A ρ v :: hN, 0, 0))
              rw [ite_eq_left hv, ite_eq_left hv, ite_eq_right ok, ite_eq_right ok,
                readMain_step_solo]
              exact decode_solo T _ ρs _ aN (o :: bN) Hr' Ls'
        · have stop : backT T (.cons ρ ρs) (.round A next) hN aN bN (v :: Hr') Ls Ls =
              T (lift A ρ v :: hN) aN bN := by
            cases Ls with
            | nil =>
              show (if v.2.2 = true then false else T (lift A ρ v :: hN) aN bN) = _
              rw [ite_eq_right hv]
            | cons o Ls' =>
              show (if v.2.2 = true then _ else T (lift A ρ v :: hN) aN bN) = _
              rw [ite_eq_right hv]
          rw [stop]
          show _ = readMain T aN bN Ls (if v.2.2 = true then
            if aliceOk A ρ v = true then
              (shape ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                (fun p => (p.1, p.2.1 + 1, p.2.2))
            else
              (shapeSolo ρs (next (lift A ρ v)) (lift A ρ v :: hN) Hr').map
                (fun p => (p.1, 0, p.2 + 1))
            else some (lift A ρ v :: hN, 0, 0))
          rw [ite_eq_right hv]
          simp [readMain, revTake]

/-- The profile of a check: the number of pairs of tapes of the ideal key on which it fires when
the parties have `a` common pieces and Bob has `e` more extra ones. The extra pieces stand at the
start of Bob's list: they belong to later rounds. -/
def profile (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (hN : List (CView L c m w)) (a e : Nat) : Nat :=
  mass (tapes (words g) e) (fun vs => mass (tapes (words g) a) (fun us =>
    if T hN (toList us) (toList vs ++ toList us) then 1 else 0))

/-- The ideal world of the earlier model depends on the check of the session with confirmation
only through its profile. The shape `none` means that the history of the earlier model does not
match the strategy. -/
theorem oldTest_profile
    (T : List (CView L c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan L c m w r) (H : List (KeyGrowth.View L m w))
    (j : Nat) :
    mass (tapes (words g) j) (fun us =>
        if oldTest T ρ plan H (toList us) (toList us) then 1 else 0) =
      match shape ρ plan [] H.reverse with
      | none => 0
      | some (hN, a, e) => if a + e ≤ j then (2^g)^(j - (a + e)) * profile T hN a e else 0 := by
  have read : ∀ us : Tape (BitVec g) j,
      oldTest T ρ plan H (toList us) (toList us) =
        readMain T [] [] (toList us).reverse (shape ρ plan [] H.reverse) :=
    fun us => decode_main T plan ρ [] [] [] H.reverse (toList us).reverse
  rw [mass_congr _ (fun us => by rw [read us])]
  cases shape ρ plan [] H.reverse with
  | none =>
    simp [readMain, mass_const]
  | some p =>
    obtain ⟨hN, a, e⟩ := p
    by_cases hle : a + e ≤ j
    · have term : ∀ us : Tape (BitVec g) j,
          (if readMain T [] [] (toList us).reverse (some (hN, a, e)) = true then 1 else 0) =
            (fun aN bN : List (BitVec g) => if T hN aN bN = true then 1 else 0)
              ((toList us).drop (j - a)) ((toList us).drop (j - (a + e))) := by
        intro us
        have len : (toList us).reverse.length = j := by
          rw [List.length_reverse, Boot.toList_length]
        have lenle : a + e ≤ (toList us).reverse.length := by rw [len]; exact hle
        show (if (if a + e ≤ (toList us).reverse.length then
            T hN (revTake a (toList us).reverse []) (revTake (a + e) (toList us).reverse [])
          else false) = true then 1 else 0) = _
        rw [ite_eq_left lenle, revTake_reverse, revTake_reverse, Boot.toList_length]
      rw [mass_congr _ term]
      refine Eq.trans (tape_profile (words g) a e j hle
        (fun aN bN : List (BitVec g) => if T hN aN bN = true then 1 else 0)) ?_
      show _ = (if a + e ≤ j then (2^g)^(j - (a + e)) * profile T hN a e else 0)
      rw [ite_eq_left hle, WC.words_length]
      rfl
    · have term : ∀ us : Tape (BitVec g) j,
          (if readMain T [] [] (toList us).reverse (some (hN, a, e)) = true then 1 else 0) =
            0 := by
        intro us
        have len : (toList us).reverse.length = j := by
          rw [List.length_reverse, Boot.toList_length]
        have lenle : ¬ (a + e ≤ (toList us).reverse.length) := by rw [len]; exact hle
        show (if (if a + e ≤ (toList us).reverse.length then _ else false) = true
          then 1 else 0) = 0
        rw [ite_eq_right lenle]
        rfl
      rw [mass_congr _ term, mass_const, Nat.mul_zero]
      show 0 = (if a + e ≤ j then (2^g)^(j - (a + e)) * profile T hN a e else 0)
      rw [ite_eq_right hle]

end Decode


/-! ## Transfer of key-use bounds to a session with confirmation -/

section Transfer

variable {K : Type} {g w c m : Nat}

private theorem sum_le_const {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

private theorem sum_affine {X : Type} (xs : List X) (a b c : Nat) (F G : X → Nat)
    (h : ∀ x, a * F x ≤ b * G x + c) : a * mass xs F ≤ b * mass xs G + xs.length * c := by
  rw [← mass_scale_left, ← mass_scale_left, ← mass_const xs c, ← mass_add]
  exact mass_mono xs h

private theorem pairSum_old (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) :
    KeyUse.pairSum keys hash (oldTest T ρ plan) (toOldPlan ρ plan) =
      mass keys (fun k => mass (words w) (fun pad =>
        pairWC hash T ρ plan [] [] [] k pad pad)) := by
  unfold KeyUse.pairSum
  exact mass_congr _ (fun k => mass_congr _ (fun pad =>
    (pairWC_eq_old hash T ρ plan k pad pad).symm))

private theorem pairSumC_swap {X : Type} (keys : List K)
    (hash : K → BitVec (g + w) → BitVec w) (xs : List X)
    (T : X → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    mass xs (fun x => pairSumC keys hash (T x) plan) =
      mass (tapes (coins c m) r) (fun ρ => mass xs (fun x =>
        mass keys (fun k => mass (words w) (fun pad =>
          pairWC hash (T x) ρ plan [] [] [] k pad pad)))) :=
  mass_swap xs (tapes (coins c m) r) _

/-- Transfer of a key-use bound. The session model is the same as in `confirm_agreed_key_upper`.
`T x` is an event when the parties' keys are used, where `x` ranges over the additional secret.
Suppose that for the ideal key the bound `cc · Σ ≤ B · (2^g)^(a+e)` holds for every history and
every shape: the parties have `a` common pieces, Bob has `e` more extra ones, and all pieces are
uniform and independent (`profile`). Then for the key grown by a session with confirmation the
event occurs no more often than the same bound allows, plus `agreedSlack` for each value of
`x`. -/
theorem confirm_key_use_bound {X : Type} {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) (xs : List X)
    (T : X → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (cc B : Nat) {r : Nat} (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete)
    (ideal : ∀ (hN : List (CView (g + w) c m w)) (a e : Nat), a + e ≤ r →
      cc * mass xs (fun x => profile (T x) hN a e) ≤ B * (2^g)^(a + e)) :
    cc * ((keys.length * 2^(g + w))^r * (2^g)^r *
        mass xs (fun x => pairSumC keys hash (T x) plan)) ≤
      ((coins c m).length)^r * ((keys.length * 2^(g + w))^r *
          (B * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) +
        cc * (xs.length * KeyUse.agreedSlack keys share g w m r)) := by
  have per : ∀ ρ : Tape (Coin c m) r,
      cc * ((keys.length * 2^(g + w))^r * (2^g)^r) *
          mass xs (fun x => mass keys (fun k => mass (words w) (fun pad =>
            pairWC hash (T x) ρ plan [] [] [] k pad pad))) ≤
        (keys.length * 2^(g + w))^r *
            (B * (keys.length * 2^w * (roundSize (g + w) m * 2^g)^r)) +
          cc * (xs.length * KeyUse.agreedSlack keys share g w m r) := by
    intro ρ
    have old := KeyUse.key_use_bound xu xs (fun x => oldTest (T x) ρ plan) cc B
      (toOldPlan ρ plan) (toOldPlan_incomplete ρ plan incomplete) (fun hist j hj => by
        rw [mass_congr _ (fun x => oldTest_profile (T x) ρ plan hist j)]
        cases shape ρ plan [] hist.reverse with
        | none =>
          show cc * mass xs (fun _ => 0) ≤ _
          rw [mass_const, Nat.mul_zero, Nat.mul_zero]
          exact Nat.zero_le _
        | some p =>
          obtain ⟨hN, a, e⟩ := p
          show cc * mass xs (fun x =>
            if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T x) hN a e else 0) ≤ _
          by_cases hle : a + e ≤ j
          · have h := ideal hN a e (by omega)
            have e1 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T x) hN a e else 0) =
                  (2^g)^(j - (a + e)) * profile (T x) hN a e := by
              intro x
              rw [ite_eq_left hle]
            rw [mass_congr _ e1, mass_scale_left, Nat.mul_left_comm]
            calc (2^g)^(j - (a + e)) * (cc * mass xs (fun x => profile (T x) hN a e))
                ≤ (2^g)^(j - (a + e)) * (B * (2^g)^(a + e)) := Nat.mul_le_mul_left _ h
              _ = B * (2^g)^j := by
                rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.sub_add_cancel hle]
          · have e0 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T x) hN a e else 0) = 0 := by
              intro x
              rw [ite_eq_right hle]
            rw [mass_congr _ e0, mass_const, Nat.mul_zero, Nat.mul_zero]
            exact Nat.zero_le _)
    rw [mass_congr _ (fun x => pairSum_old keys hash (T x) ρ plan)] at old
    rw [Nat.mul_assoc]
    exact old
  have s := sum_le_const (tapes (coins c m) r) _ _ _ per
  rw [WC.tapes_length, Nat.mul_assoc] at s
  rw [pairSumC_swap]
  exact s

/-- Transfer of indistinguishability of two ways of using the key. If for the ideal key the checks
`T0 x` and `T1 x` fire equally often for every history and every shape, then for the key grown by
a session with confirmation the first fires no more often than the second, plus
`2 · agreedSlack` for each value of `x`. -/
theorem confirm_key_use_indist {X : Type} {share : Nat} {keys : List K}
    {hash : K → BitVec (g + w) → BitVec w} (xu : ExactXU keys hash share) (xs : List X)
    (T0 T1 : X → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool)
    {r : Nat} (plan : CPlan (g + w) c m w r) (incomplete : plan.Incomplete)
    (same : ∀ (hN : List (CView (g + w) c m w)) (a e : Nat),
      mass xs (fun x => profile (T0 x) hN a e) = mass xs (fun x => profile (T1 x) hN a e)) :
    (keys.length * 2^(g + w))^r * (2^g)^r *
        mass xs (fun x => pairSumC keys hash (T0 x) plan) ≤
      (keys.length * 2^(g + w))^r * (2^g)^r *
          mass xs (fun x => pairSumC keys hash (T1 x) plan) +
        ((coins c m).length)^r * (2 * (xs.length * KeyUse.agreedSlack keys share g w m r)) := by
  have per : ∀ ρ : Tape (Coin c m) r,
      (keys.length * 2^(g + w))^r * (2^g)^r *
          mass xs (fun x => mass keys (fun k => mass (words w) (fun pad =>
            pairWC hash (T0 x) ρ plan [] [] [] k pad pad))) ≤
        (keys.length * 2^(g + w))^r * (2^g)^r *
            mass xs (fun x => mass keys (fun k => mass (words w) (fun pad =>
              pairWC hash (T1 x) ρ plan [] [] [] k pad pad))) +
          2 * (xs.length * KeyUse.agreedSlack keys share g w m r) := by
    intro ρ
    have old := KeyUse.key_use_indist xu xs (fun x => oldTest (T0 x) ρ plan)
      (fun x => oldTest (T1 x) ρ plan) (toOldPlan ρ plan)
      (toOldPlan_incomplete ρ plan incomplete) (fun hist j => by
        rw [mass_congr _ (fun x => oldTest_profile (T0 x) ρ plan hist j),
          mass_congr _ (fun x => oldTest_profile (T1 x) ρ plan hist j)]
        cases shape ρ plan [] hist.reverse with
        | none => rfl
        | some p =>
          obtain ⟨hN, a, e⟩ := p
          show mass xs (fun x =>
              if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T0 x) hN a e else 0) =
            mass xs (fun x =>
              if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T1 x) hN a e else 0)
          by_cases hle : a + e ≤ j
          · have e0 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T0 x) hN a e else 0) =
                  (2^g)^(j - (a + e)) * profile (T0 x) hN a e := by
              intro x
              rw [ite_eq_left hle]
            have e1 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T1 x) hN a e else 0) =
                  (2^g)^(j - (a + e)) * profile (T1 x) hN a e := by
              intro x
              rw [ite_eq_left hle]
            rw [mass_congr _ e0, mass_congr _ e1, mass_scale_left, mass_scale_left,
              same hN a e]
          · have e0 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T0 x) hN a e else 0) = 0 := by
              intro x
              rw [ite_eq_right hle]
            have e1 : ∀ x : X,
                (if a + e ≤ j then (2^g)^(j - (a + e)) * profile (T1 x) hN a e else 0) = 0 := by
              intro x
              rw [ite_eq_right hle]
            rw [mass_congr _ e0, mass_congr _ e1])
    rw [mass_congr _ (fun x => pairSum_old keys hash (T0 x) ρ plan),
      mass_congr _ (fun x => pairSum_old keys hash (T1 x) ρ plan)] at old
    exact old
  have s := sum_affine (tapes (coins c m) r) _ _ _ _ _ per
  rw [WC.tapes_length] at s
  rw [pairSumC_swap, pairSumC_swap]
  exact s

end Transfer


/-! ## The data phase when Bob may have extra key pieces -/

section Data

variable {d v : Nat}

/-- The pieces of Bob's key that have a counterpart at Alice: the last `|aN|` elements of Bob's
list. The lists run from the last round to the first, so these are the pieces of the same rounds
as Alice's. -/
def shared {X : Type} (aN bN : List X) : List X := bN.drop (bN.length - aN.length)

/-- Bob's extra key pieces: the rounds that he accepted already without Alice. -/
def extra {X : Type} (aN bN : List X) : List X := bN.take (bN.length - aN.length)

theorem shared_append {X : Type} (E aN : List X) : shared aN (E ++ aN) = aN := by
  unfold shared
  have e : (E ++ aN).length - aN.length = E.length := by
    rw [List.length_append]
    omega
  rw [e, List.drop_left]

theorem extra_append {X : Type} (E aN : List X) : extra aN (E ++ aN) = E := by
  unfold extra
  have e : (E ++ aN).length - aN.length = E.length := by
    rw [List.length_append]
    omega
  rw [e, List.take_left]

/-- What the adversary sees when it hands Bob packets for the extra pieces. In these slots Alice
sends nothing: from the strategy only the packet that she issues on an empty packet is taken.
Bob's reply enters the observation. -/
def injectViews (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → List (Seen d v)
  | .send _ deliver next, b :: bs =>
    ((0, 0), verify h b (deliver (0, 0))) ::
      injectViews h (next (0, 0) (verify h b (deliver (0, 0)))) bs
  | _, _ => []

/-- A forgery against an extra piece: Bob accepted a packet that Alice did not send. -/
def injectForged (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → Bool
  | .send _ deliver next, b :: bs =>
    verify h b (deliver (0, 0)) ||
      injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) bs
  | _, _ => false

/-- The adversary's observations in the data phase. Alice's slots come first: she takes pieces
from `as`, Bob takes the pieces of the same rounds from `bs`. When Alice's pieces run out, the
adversary hands Bob packets for the extra pieces `ex`. -/
def viewsC (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → List (BitVec (d + v)) → List (BitVec (d + v)) →
      List (Seen d v)
  | .send x deliver next, a :: as, b :: bs, ex =>
    (sealPacket h a x, verify h b (deliver (sealPacket h a x))) ::
      viewsC h (next (sealPacket h a x) (verify h b (deliver (sealPacket h a x)))) as bs ex
  | plan, _, _, ex => injectViews h plan ex

/-- A forgery in the data phase: in Alice's slot Bob accepted a packet and obtained a text
different from her message, or Bob accepted a packet for an extra piece. -/
def forgedC (h : BitVec d → BitVec v) :
    DataPlan d v → List (BitVec (d + v)) → List (BitVec (d + v)) → List (BitVec (d + v)) →
      Bool
  | .send x deliver next, a :: as, b :: bs, ex =>
    (verify h b (deliver (sealPacket h a x)) &&
        decide ((deliver (sealPacket h a x)).1 ^^^ outOf b ≠ x)) ||
      forgedC h (next (sealPacket h a x) (verify h b (deliver (sealPacket h a x)))) as bs ex
  | plan, _, _, ex => injectForged h plan ex

end Data


/-! ## Data on an ideal key with extra pieces at Bob -/

section Ideal

variable {d v : Nat}

private theorem seal_mass (h : BitVec d → BitVec v) (x : BitVec d)
    (F : Packet d v → BitVec v → Nat) :
    mass (words (d + v)) (fun u => F (sealPacket h u x) (padOf u)) =
      mass (words d) (fun c => mass (words v) (fun b => F (c, tag h b c) b)) := by
  rw [KeyGrowth.mass_split]
  simp only [sealPacket, KeyGrowth.outOf_joinKey, KeyGrowth.padOf_joinKey]
  exact xor_mass x (fun c => mass (words v) (fun b => F (c, tag h b c) b))

/-- Any adversary packet passes Bob's check on exactly `2^d` key pieces out of `2^(d+v)`: exactly
one tag mask out of `2^v` fits. The hash function is arbitrary and may be known. -/
theorem verify_count (h : BitVec d → BitVec v) (pk : Packet d v) :
    mass (words (d + v)) (fun b => if verify h b pk then 1 else 0) = 2^d := by
  rw [KeyGrowth.mass_split]
  have inner : ∀ o : BitVec d,
      mass (words v) (fun p => if verify h (joinKey o p) pk = true then 1 else 0) = 1 := by
    intro o
    have e : ∀ p : BitVec v,
        (if verify h (joinKey o p) pk = true then 1 else 0) =
          (if p = h pk.1 ^^^ pk.2 then (fun _ : BitVec v => 1) p else 0) := by
      intro p
      unfold verify
      rw [KeyGrowth.padOf_joinKey]
      by_cases hp : p = h pk.1 ^^^ pk.2
      · subst hp
        have t : tag h (h pk.1 ^^^ pk.2) pk.1 = pk.2 := by
          unfold WC.tag
          exact xor_cancel_left _ _
        simp [t]
      · have t : ¬ (tag h p pk.1 = pk.2) := by
          intro t
          apply hp
          unfold WC.tag at t
          rw [← t, xor_cancel_left]
        simp [t, hp]
    rw [mass_congr _ e, mass_pick]
  rw [mass_congr _ inner, mass_const, WC.words_length, Nat.mul_one]

theorem injectForged_nil (h : BitVec d → BitVec v) (plan : DataPlan d v) :
    injectForged h plan [] = false := by
  cases plan <;> rfl

private theorem sum_le_const' {X : Type} (xs : List X) (c d : Nat) (F : X → Nat)
    (h : ∀ x, c * F x ≤ d) : c * mass xs F ≤ xs.length * d := by
  rw [← mass_scale_left, ← mass_const xs d]
  exact mass_mono xs h

/-- Packets for the extra pieces on an ideal key. The extra pieces are uniform, independent and
unknown to the adversary; it has one attempt per piece, and it chooses the next one from Bob's
replies. Then at least one of the `e` attempts passes in at most the fraction `e / 2^v` of the
variants. The hash function is arbitrary and may be known to the adversary. -/
theorem inject_bound (h : BitVec d → BitVec v) :
    ∀ (e : Nat) (plan : DataPlan d v),
      2^v * mass (tapes (words (d + v)) e) (fun vs =>
          if injectForged h plan (toList vs) then 1 else 0) ≤ e * (2^(d + v))^e := by
  intro e
  induction e with
  | zero =>
    intro plan
    rw [mass_tapes_zero]
    have z : injectForged h plan (toList (Tape.nil : Tape (BitVec (d + v)) 0)) = false :=
      injectForged_nil h plan
    rw [z]
    simp
  | succ e ih =>
    intro plan
    cases plan with
    | done =>
      have z : ∀ vs : Tape (BitVec (d + v)) (e+1),
          (if injectForged h (DataPlan.done : DataPlan d v) (toList vs) = true then 1 else 0) =
            0 := by
        intro vs
        cases vs
        rfl
      rw [mass_congr _ z, mass_const, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
    | send x deliver next =>
      rw [mass_tapes]
      have split : ∀ (b : BitVec (d + v)) (vs : Tape (BitVec (d + v)) e),
          (if injectForged h (.send x deliver next) (toList (Tape.cons b vs)) = true
            then 1 else 0) ≤
            (if verify h b (deliver (0, 0)) = true then 1 else 0) +
              (if injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) (toList vs) = true
                then 1 else 0) := by
        intro b vs
        show (if (verify h b (deliver (0, 0)) ||
            injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) (toList vs)) = true
          then 1 else 0) ≤ _
        by_cases hv : verify h b (deliver (0, 0)) = true
        · rw [hv]
          exact Nat.le_add_right 1 _
        · have hf : verify h b (deliver (0, 0)) = false := Bool.eq_false_iff.mpr hv
          rw [hf]
          exact Nat.le_of_eq (Nat.zero_add _).symm
      have first : 2^v * mass (words (d + v)) (fun b =>
            mass (tapes (words (d + v)) e) (fun _ =>
              if verify h b (deliver (0, 0)) = true then 1 else 0)) =
          (2^(d + v))^e * 2^(d + v) := by
        rw [mass_congr _ (fun b => mass_const _ _), mass_scale_left, verify_count,
          WC.tapes_length, WC.words_length, Nat.pow_add 2 d v]
        ac_rfl
      have second : 2^v * mass (words (d + v)) (fun b =>
            mass (tapes (words (d + v)) e) (fun vs =>
              if injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) (toList vs) = true
                then 1 else 0)) ≤
          2^(d + v) * (e * (2^(d + v))^e) := by
        have s := sum_le_const' (words (d + v)) (2^v) (e * (2^(d + v))^e) _
          (fun b => ih (next (0, 0) (verify h b (deliver (0, 0)))))
        rw [WC.words_length] at s
        exact s
      calc 2^v * mass (words (d + v)) (fun b => mass (tapes (words (d + v)) e) (fun vs =>
              if injectForged h (.send x deliver next) (toList (Tape.cons b vs)) = true
                then 1 else 0))
          ≤ 2^v * mass (words (d + v)) (fun b => mass (tapes (words (d + v)) e) (fun vs =>
              (if verify h b (deliver (0, 0)) = true then 1 else 0) +
                (if injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) (toList vs) = true
                  then 1 else 0))) :=
            Nat.mul_le_mul_left _ (mass_mono _ (fun b => mass_mono _ (fun vs => split b vs)))
        _ = 2^v * mass (words (d + v)) (fun b =>
                mass (tapes (words (d + v)) e) (fun _ =>
                  if verify h b (deliver (0, 0)) = true then 1 else 0)) +
              2^v * mass (words (d + v)) (fun b =>
                mass (tapes (words (d + v)) e) (fun vs =>
                  if injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) (toList vs) =
                    true then 1 else 0)) := by
            rw [mass_congr _ (fun b => mass_add _ _ _), mass_add, Nat.mul_add]
        _ ≤ (2^(d + v))^e * 2^(d + v) + 2^(d + v) * (e * (2^(d + v))^e) := by
            rw [first]
            exact Nat.add_le_add_left second _
        _ = (e + 1) * (2^(d + v))^(e+1) := by
            rw [Nat.pow_succ, Nat.succ_mul, Nat.add_comm]
            congr 1
            ac_rfl

/-- The strategy that remains after Alice's slots when the parties' pieces are equal. -/
def rest (h : BitVec d → BitVec v) : DataPlan d v → List (BitVec (d + v)) → DataPlan d v
  | .send x deliver next, a :: as =>
    rest h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as
  | plan, _ => plan

/-- When the parties' pieces are equal, a forgery in the data phase is a forgery in Alice's slots
(`KeyUse.dataForged`) or a forgery against an extra piece by the remaining strategy. -/
theorem forgedC_diag (h : BitVec d → BitVec v) :
    ∀ (as : List (BitVec (d + v))) (plan : DataPlan d v) (ex : List (BitVec (d + v))),
      forgedC h plan as as ex = (dataForged h plan as as || injectForged h (rest h plan as) ex)
  | [], plan, ex => by cases plan <;> rfl
  | _ :: _, .done, _ => rfl
  | a :: as, .send x deliver next, ex => by
    show (verify h a (deliver (sealPacket h a x)) &&
          decide ((deliver (sealPacket h a x)).1 ^^^ outOf a ≠ x) ||
        forgedC h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as as ex) =
      (verify h a (deliver (sealPacket h a x)) &&
          decide ((deliver (sealPacket h a x)).1 ^^^ outOf a ≠ x) ||
        dataForged h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as as ||
        injectForged h
          (rest h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as) ex)
    rw [forgedC_diag h as _ ex, Bool.or_assoc]

/-- Authenticity of the data on an ideal key when Bob has `e` extra pieces. The parties have `a`
common pieces; all pieces are uniform and independent; the tag hash key is uniform on `dkeys`,
the family is AXU with parameter `bound`, and `bound` is at least the fraction `1 / 2^v`. Then
a forgery, that is, a foreign text in Alice's slot or an accepted packet for an extra piece,
occurs in at most the fraction `(a + e) · bound / dkeys.length` of the variants. -/
theorem ideal_forgedC {KD : Type} {bound : Nat} {dkeys : List KD}
    {dhash : KD → BitVec d → BitVec v} (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) (plan : DataPlan d v) (a e : Nat) :
    mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
      mass (tapes (words (d + v)) a) (fun us =>
        if forgedC (dhash kd) plan (toList us) (toList us) (toList vs) then 1 else 0))) ≤
      (a + e) * bound * (2^(d + v))^(a + e) := by
  have split : ∀ (kd : KD) (vs : Tape (BitVec (d + v)) e) (us : Tape (BitVec (d + v)) a),
      (if forgedC (dhash kd) plan (toList us) (toList us) (toList vs) = true then 1 else 0) ≤
        (if dataForged (dhash kd) plan (toList us) (toList us) = true then 1 else 0) +
          (if injectForged (dhash kd) (rest (dhash kd) plan (toList us)) (toList vs) = true
            then 1 else 0) := by
    intro kd vs us
    rw [forgedC_diag]
    cases dataForged (dhash kd) plan (toList us) (toList us) <;>
      cases injectForged (dhash kd) (rest (dhash kd) plan (toList us)) (toList vs) <;> simp
  have h1 : mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun _ =>
        mass (tapes (words (d + v)) a) (fun us =>
          if dataForged (dhash kd) plan (toList us) (toList us) = true then 1 else 0))) ≤
      (2^(d + v))^e * (a * bound * (2^(d + v))^a) := by
    rw [mass_congr _ (fun kd => mass_const _ _), mass_scale_left, WC.tapes_length,
      WC.words_length]
    exact Nat.mul_le_mul_left _ (KeyUse.ideal_data_forgery axu plan a)
  have h2 : 2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
        mass (tapes (words (d + v)) a) (fun us =>
          if injectForged (dhash kd) (rest (dhash kd) plan (toList us)) (toList vs) = true
            then 1 else 0))) ≤
      dkeys.length * ((2^(d + v))^a * (e * (2^(d + v))^e)) := by
    apply sum_le_const'
    intro kd
    rw [mass_swap, ← WC.words_length (d + v), ← WC.tapes_length (words (d + v)) a]
    apply sum_le_const'
    intro us
    rw [WC.words_length]
    exact inject_bound (dhash kd) e _
  have total : 2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
        mass (tapes (words (d + v)) a) (fun us =>
          if forgedC (dhash kd) plan (toList us) (toList us) (toList vs) then 1 else 0))) ≤
      2^v * ((a + e) * bound * (2^(d + v))^(a + e)) := by
    calc 2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
            mass (tapes (words (d + v)) a) (fun us =>
              if forgedC (dhash kd) plan (toList us) (toList us) (toList vs) then 1 else 0)))
        ≤ 2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
            mass (tapes (words (d + v)) a) (fun us =>
              (if dataForged (dhash kd) plan (toList us) (toList us) = true then 1 else 0) +
                (if injectForged (dhash kd) (rest (dhash kd) plan (toList us)) (toList vs) =
                  true then 1 else 0)))) :=
          Nat.mul_le_mul_left _ (mass_mono _ (fun kd => mass_mono _ (fun vs =>
            mass_mono _ (fun us => split kd vs us))))
      _ = 2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun _ =>
              mass (tapes (words (d + v)) a) (fun us =>
                if dataForged (dhash kd) plan (toList us) (toList us) = true then 1 else 0))) +
            2^v * mass dkeys (fun kd => mass (tapes (words (d + v)) e) (fun vs =>
              mass (tapes (words (d + v)) a) (fun us =>
                if injectForged (dhash kd) (rest (dhash kd) plan (toList us)) (toList vs) =
                  true then 1 else 0))) := by
          rw [mass_congr _ (fun kd => (mass_congr _ (fun vs => mass_add _ _ _)).trans
            (mass_add _ _ _)), mass_add, Nat.mul_add]
      _ ≤ 2^v * ((2^(d + v))^e * (a * bound * (2^(d + v))^a)) +
            dkeys.length * ((2^(d + v))^a * (e * (2^(d + v))^e)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
      _ ≤ 2^v * ((2^(d + v))^e * (a * bound * (2^(d + v))^a)) +
            bound * 2^v * ((2^(d + v))^a * (e * (2^(d + v))^e)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ big) _
      _ = 2^v * ((a + e) * bound * (2^(d + v))^(a + e)) := by
          rw [Nat.pow_add (2^(d + v)) a e, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          congr 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_left total (Nat.two_pow_pos v)

theorem injectViews_blank (h : BitVec d → BitVec v) :
    ∀ (ex : List (BitVec (d + v))) (plan : DataPlan d v),
      injectViews h plan.blank ex = injectViews h plan ex
  | [], plan => by cases plan <;> rfl
  | _ :: _, .done => rfl
  | b :: bs, .send x deliver next => by
    show ((0, 0), verify h b (deliver (0, 0))) ::
        injectViews h (next (0, 0) (verify h b (deliver (0, 0)))).blank bs =
      ((0, 0), verify h b (deliver (0, 0))) ::
        injectViews h (next (0, 0) (verify h b (deliver (0, 0)))) bs
    rw [injectViews_blank h bs _]

/-- Perfect secrecy of the data on an ideal key when Bob has extra pieces `ex`. The hash function
is arbitrary and may be known; the common pieces are uniform and independent. For any check on
the adversary's observations, the number of key tapes on which it fires does not depend on
Alice's messages: it is the same as when zeros are sent. The attempts against the extra pieces do
not depend on the messages at all. -/
theorem ideal_viewsC_secrecy (h : BitVec d → BitVec v) (ex : List (BitVec (d + v))) :
    ∀ (n : Nat) (plan : DataPlan d v) (T : List (Seen d v) → Bool),
      mass (tapes (words (d + v)) n)
          (fun us => if T (viewsC h plan (toList us) (toList us) ex) then 1 else 0) =
        mass (tapes (words (d + v)) n)
          (fun us => if T (viewsC h plan.blank (toList us) (toList us) ex) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro plan T
    rw [mass_tapes_zero, mass_tapes_zero]
    have e0 : ∀ p : DataPlan d v,
        viewsC h p (toList (Tape.nil : Tape (BitVec (d + v)) 0))
          (toList (Tape.nil : Tape (BitVec (d + v)) 0)) ex = injectViews h p ex := by
      intro p
      cases p <;> rfl
    rw [e0, e0, injectViews_blank]
  | succ n ih =>
    intro plan T
    cases plan with
    | done => rfl
    | send x deliver next =>
      have L : ∀ (x' : BitVec d) (nxt : Packet d v → Bool → DataPlan d v),
          mass (tapes (words (d + v)) (n+1)) (fun us =>
            if T (viewsC h (.send x' deliver nxt) (toList us) (toList us) ex) then 1 else 0) =
          mass (words d) (fun c => mass (words v) (fun b =>
            mass (tapes (words (d + v)) n) (fun us =>
              if T (((c, tag h b c),
                  decide (tag h b (deliver (c, tag h b c)).1 = (deliver (c, tag h b c)).2)) ::
                viewsC h (nxt (c, tag h b c)
                  (decide (tag h b (deliver (c, tag h b c)).1 = (deliver (c, tag h b c)).2)))
                  (toList us) (toList us) ex) then 1 else 0))) := by
        intro x' nxt
        rw [mass_tapes]
        exact seal_mass h x' (fun p b => mass (tapes (words (d + v)) n) (fun us =>
          if T ((p, decide (tag h b (deliver p).1 = (deliver p).2)) ::
            viewsC h (nxt p (decide (tag h b (deliver p).1 = (deliver p).2)))
              (toList us) (toList us) ex) then 1 else 0))
      refine (L x next).trans (Eq.trans ?_ (L 0 (fun p ok => (next p ok).blank)).symm)
      apply mass_congr
      intro c
      apply mass_congr
      intro b
      exact ih (next _ _) (fun vs => T (_ :: vs))

end Ideal


/-! ## Data on a key grown by a session with confirmation -/

section Use

variable {K KD : Type} {d v w c m : Nat}

/-- A forgery in the data phase on the outputs of a session with confirmation. The adversary
chooses the strategy from the session history. In Alice's slots it takes her key pieces, and Bob
takes the pieces of the same rounds (`shared`). When Alice's pieces run out, the remaining
strategy hands Bob packets for his extra pieces (`extra`), starting with the last round. For the
adversary to inject nothing, its strategy must end. -/
def useForged (dhash : KD → BitVec d → BitVec v)
    (data : List (CView ((d + v) + w) c m w) → DataPlan d v) (kd : KD) :
    List (CView ((d + v) + w) c m w) → List (BitVec (d + v)) → List (BitVec (d + v)) → Bool :=
  fun hN aN bN => forgedC (dhash kd) (data hN) aN (shared aN bN) (extra aN bN)

/-- The adversary's observations in the data phase on the outputs of a session with
confirmation. -/
def useViews (dhash : KD → BitVec d → BitVec v)
    (data : List (CView ((d + v) + w) c m w) → DataPlan d v) (kd : KD) :
    List (CView ((d + v) + w) c m w) → List (BitVec (d + v)) → List (BitVec (d + v)) →
      List (Seen d v) :=
  fun hN aN bN => viewsC (dhash kd) (data hN) aN (shared aN bN) (extra aN bN)

/-- Authenticity of the data when the adversary replaces Bob's reply (T10 without the assumption
of honest delivery of the reply). Session: the model of `confirm_agreed_key_upper`. Then the data
phase: the adversary's strategy depends on the session history; the parties' pieces are matched
by round number; for Bob's extra pieces the adversary hands in its own packets. The data tag hash
key is uniform on `dkeys` and is not used in the session; the family is AXU with parameter
`bound`, not less than the fraction `1 / 2^v`. The fraction of variants in which Bob obtained a
text different from Alice's message, or accepted a packet for an extra piece, is at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w)`: the same bound as in
`KeyUse.data_forgery_bound`. The count stops if Alice continued after Bob's rejection
(`false_ack_sum_bound`). -/
theorem confirm_data_forgery_bound {share bound : Nat} {keys : List K} {dkeys : List KD}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) {r : Nat}
    (plan : CPlan ((d + v) + w) c m w r) (incomplete : plan.Incomplete)
    (data : List (CView ((d + v) + w) c m w) → DataPlan d v) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSumC keys hash (useForged dhash data kd) plan) ≤
      ((coins c m).length)^r * ((keys.length * 2^((d + v) + w))^r *
          (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
        dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r) := by
  have h := confirm_key_use_bound xu dkeys (useForged dhash data) 1 (r * bound) plan incomplete
    (fun hN a e hle => by
      rw [Nat.one_mul]
      have prof : ∀ kd : KD, profile (useForged dhash data kd) hN a e =
          mass (tapes (words (d + v)) e) (fun vs => mass (tapes (words (d + v)) a) (fun us =>
            if forgedC (dhash kd) (data hN) (toList us) (toList us) (toList vs)
              then 1 else 0)) := by
        intro kd
        unfold profile useForged
        apply mass_congr
        intro vs
        apply mass_congr
        intro us
        rw [shared_append, extra_append]
      rw [mass_congr _ prof]
      exact Nat.le_trans (ideal_forgedC axu big (data hN) a e)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)))
  rw [Nat.one_mul, Nat.one_mul] at h
  exact h

/-- Secrecy of the data when the adversary replaces Bob's reply (T10 without the assumption of
honest delivery of the reply). The model is the same as in `confirm_data_forgery_bound`; nothing
is required of the data tag hash. Two series of messages under the same delivery strategy. A
check on everything the adversary sees fires on the first series no more often than on the
second, with tolerance `2 · agreedSlack`, that is, `12r · (1 / 2^(d+v+w) + 1 / 2^w)` in
fractions, as in `KeyUse.data_secrecy`. -/
theorem confirm_data_secrecy {share : Nat} {keys : List K} (dkeys : List KD)
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : CPlan ((d + v) + w) c m w r) (incomplete : plan.Incomplete)
    (data0 data1 : List (CView ((d + v) + w) c m w) → DataPlan d v)
    (sameAttack : ∀ hN, (data0 hN).blank = (data1 hN).blank)
    (test : List (CView ((d + v) + w) c m w) → List (Seen d v) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        mass dkeys (fun kd => pairSumC keys hash
          (fun hN aN bN => test hN (useViews dhash data0 kd hN aN bN)) plan) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          mass dkeys (fun kd => pairSumC keys hash
            (fun hN aN bN => test hN (useViews dhash data1 kd hN aN bN)) plan) +
        ((coins c m).length)^r *
          (2 * (dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)) :=
  confirm_key_use_indist xu dkeys
    (fun kd hN aN bN => test hN (useViews dhash data0 kd hN aN bN))
    (fun kd hN aN bN => test hN (useViews dhash data1 kd hN aN bN)) plan incomplete
    (fun hN a e => by
      apply mass_congr
      intro kd
      unfold profile useViews
      apply mass_congr
      intro vs
      have e0 : ∀ us : Tape (BitVec (d + v)) a,
          (if test hN (viewsC (dhash kd) (data0 hN) (toList us)
              (shared (toList us) (toList vs ++ toList us))
              (extra (toList us) (toList vs ++ toList us))) = true then 1 else 0) =
            (if test hN (viewsC (dhash kd) (data0 hN) (toList us) (toList us) (toList vs)) = true
              then 1 else 0) := by
        intro us
        rw [shared_append, extra_append]
      have e1 : ∀ us : Tape (BitVec (d + v)) a,
          (if test hN (viewsC (dhash kd) (data1 hN) (toList us)
              (shared (toList us) (toList vs ++ toList us))
              (extra (toList us) (toList vs ++ toList us))) = true then 1 else 0) =
            (if test hN (viewsC (dhash kd) (data1 hN) (toList us) (toList us) (toList vs)) = true
              then 1 else 0) := by
        intro us
        rw [shared_append, extra_append]
      rw [mass_congr _ e0, mass_congr _ e1,
        ideal_viewsC_secrecy (dhash kd) (toList vs) a (data0 hN) (test hN),
        ideal_viewsC_secrecy (dhash kd) (toList vs) a (data1 hN) (test hN), sameAttack hN])

/-! ### Operation without interference -/

theorem forgedC_nil_extra (h : BitVec d → BitVec v) (plan : DataPlan d v)
    (as : List (BitVec (d + v))) : forgedC h plan as as [] = dataForged h plan as as := by
  rw [forgedC_diag, injectForged_nil, Bool.or_false]

theorem viewsC_nil_extra (h : BitVec d → BitVec v) :
    ∀ (as : List (BitVec (d + v))) (plan : DataPlan d v),
      viewsC h plan as as [] = dataViews h plan as as
  | [], plan => by cases plan <;> rfl
  | _ :: _, .done => rfl
  | a :: as, .send x deliver next => by
    show (sealPacket h a x, verify h a (deliver (sealPacket h a x))) ::
        viewsC h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as as [] =
      (sealPacket h a x, verify h a (deliver (sealPacket h a x))) ::
        dataViews h (next (sealPacket h a x) (verify h a (deliver (sealPacket h a x)))) as as
    rw [viewsC_nil_extra h as _]

/-- In a session without interference, a check that does not fire on equal outputs of the parties
fires in no variant at all: the parties' outputs are always equal. -/
theorem honest_pair_zero {g : Nat} (hash : K → BitVec (g + w) → BitVec w)
    (taps : Tape Bool (m+1))
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool)
    (same : ∀ hN o, T hN o o = false) :
    ∀ (r : Nat) (ρ : Tape (Coin c m) r) (hN : List (CView (g + w) c m w))
      (o : List (BitVec g)) (k : K) (pad : BitVec w),
      pairWC hash T ρ (honestPlan (g + w) taps r) hN o o k pad pad = 0 := by
  intro r
  induction r with
  | zero =>
    intro ρ hN o k pad
    cases ρ
    simp [honestPlan, pairWC, same]
  | succ r ih =>
    intro ρ hN o k pad
    cases ρ with
    | cons ρ ρs =>
      rw [honestPlan, pairWC]
      refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
        (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
      · obtain ⟨ans, bk, ok⟩ := honest_round hash taps ρ k pad key masks
        rw [ite_eq_left ans, ite_eq_left ok, bk]
        exact ih ρs _ _ k _
      · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- When the parties' outputs are equal and data delivery is honest, there are no forgeries and
Bob accepts every packet. -/
private theorem relay_quiet (dhash : KD → BitVec d → BitVec v) (kd : KD)
    (xs : List (BitVec d)) (hN : List (CView ((d + v) + w) c m w))
    (o : List (BitVec (d + v))) :
    (useForged dhash (fun _ => relay xs) kd hN o o ||
      !(useViews dhash (fun _ => relay xs) kd hN o o).all (fun s => s.2)) = false := by
  have hd := KeyUse.honest_data (dhash kd) xs o
  have sh : shared o o = o := by simp [shared]
  have ex : extra o o = [] := by simp [extra]
  show (forgedC (dhash kd) (relay xs) o (shared o o) (extra o o) ||
    !(viewsC (dhash kd) (relay xs) o (shared o o) (extra o o)).all (fun s => s.2)) = false
  rw [sh, ex, forgedC_nil_extra, viewsC_nil_extra, hd.1, List.all_eq_true.mpr hd.2]
  rfl

/-- The whole pipeline without interference in the new model. In the session the adversary only
reads the channels and passes Bob's replies on as they are; data packets are delivered as they
are. Then for every randomness there is no variant in which Bob rejected a packet or obtained a
text different from Alice's message. Bob has no extra pieces, so there is nothing to inject
packets against. -/
theorem honest_confirm_use (keys : List K) (hash : K → BitVec ((d + v) + w) → BitVec w)
    (dhash : KD → BitVec d → BitVec v) (kd : KD) (taps : Tape Bool (m+1))
    (xs : List (BitVec d)) (r : Nat) :
    pairSumC keys hash
      (fun hN aN bN => useForged dhash (fun _ => relay xs) kd hN aN bN ||
        !(useViews dhash (fun _ => relay xs) kd hN aN bN).all (fun s => s.2))
      (honestPlan (c := c) ((d + v) + w) taps r) = 0 := by
  unfold pairSumC
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    honest_pair_zero hash taps _ (fun hN o => relay_quiet dhash kd xs hN o) r ρ [] [] k pad)))]
  simp [mass_const]

/-! ### Bob has at least as many pieces as Alice -/

private theorem solo_longer {g : Nat} (hash : K → BitVec (g + w) → BitVec w) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    ∀ (ρs : Tape (Coin c m) r) (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g))
      (k : K) (padB : BitVec w), aN.length ≤ bN.length →
      soloW hash (fun _ a b => decide (b.length < a.length)) ρs plan hN aN bN k padB = 0 := by
  induction plan with
  | done =>
    intro ρs hN aN bN k padB le
    cases ρs
    have no : ¬ (bN.length < aN.length) := Nat.not_lt.mpr le
    simp [soloW, no]
  | @round r A next ih =>
    intro ρs hN aN bN k padB le
    cases ρs with
    | cons ρ ρs =>
      have no : ¬ (bN.length < aN.length) := Nat.not_lt.mpr le
      rw [soloW]
      split
      · rw [ih _ ρs _ aN (outOf (soloKey A) :: bN) k _ (Nat.le_succ_of_le le), Nat.mul_zero]
      · simp [no]

/-- In a session with confirmation Bob never has fewer key pieces than Alice: there are no such
variants for any adversary strategy. Hence the data phase has no slots in which Alice sent a
packet and Bob has no piece of the same round. -/
theorem bob_not_shorter {g : Nat} (keys : List K) (hash : K → BitVec (g + w) → BitVec w)
    {r : Nat} (plan : CPlan (g + w) c m w r) :
    pairSumC keys hash (fun _ a b => decide (b.length < a.length)) plan = 0 := by
  have main : ∀ {r : Nat} (plan : CPlan (g + w) c m w r) (ρs : Tape (Coin c m) r)
      (hN : List (CView (g + w) c m w)) (aN bN : List (BitVec g)) (k : K)
      (padA padB : BitVec w), aN.length ≤ bN.length →
      pairWC hash (fun _ a b => decide (b.length < a.length)) ρs plan hN aN bN k padA padB =
        0 := by
    intro r plan
    induction plan with
    | done =>
      intro ρs hN aN bN k padA padB le
      cases ρs
      have no : ¬ (bN.length < aN.length) := Nat.not_lt.mpr le
      simp [pairWC, no]
    | @round r A next ih =>
      intro ρs hN aN bN k padA padB le
      cases ρs with
      | cons ρ ρs =>
        have no : ¬ (bN.length < aN.length) := Nat.not_lt.mpr le
        rw [pairWC]
        refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (g + w)) m) (fun _ => 0)) _
          (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
        · split
          · split
            · exact ih _ ρs _ _ _ k _ _ (Nat.succ_le_succ le)
            · exact solo_longer hash _ ρs _ aN _ k _ (Nat.le_succ_of_le le)
          · simp [no]
        · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]
  unfold pairSumC
  rw [mass_congr _ (fun ρ => mass_congr _ (fun k => mass_congr _ (fun pad =>
    main plan ρ [] [] [] k pad pad (Nat.le_refl _))))]
  simp [mass_const]

end Use


/-! ## The broker only at the start, replaced reply and data: the whole pipeline -/

section BootUse

variable {KH KD K : Type} {g₀ w₀ m₀ r₀ : Nat} {d v w c m : Nat}

private theorem swap_coins' {X Y Z : Type} (xs : List X) (ys : List Y) (zs : List Z)
    (f : Z → X → Y → Nat) :
    mass xs (fun x => mass ys (fun y => mass zs (fun z => f z x y))) =
      mass zs (fun z => mass xs (fun x => mass ys (fun y => f z x y))) := by
  refine Eq.trans (mass_congr _ (fun x => mass_swap ys zs _)) ?_
  exact mass_swap xs zs _

private theorem pairWC_le' {g : Nat} (hash : K → BitVec (g + w) → BitVec w)
    (T : List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (ρ : Tape (Coin c m) r) (plan : CPlan (g + w) c m w r) (k : K) (padA padB : BitVec w) :
    pairWC hash T ρ plan [] [] [] k padA padB ≤ (roundSize (g + w) m)^r := by
  rw [pairWC_eq_old]
  exact Nat.le.intro (KeyUse.pairW_compl hash (oldTest T ρ plan) (toOldPlan ρ plan) [] [] []
    k padA padB)

/-- The sum over the initial secrets of the counter of a session with confirmation is the sum
over the data tag hash key of `pairSumC`. -/
private theorem seedSum_pairSumC {g : Nat} (dkeys : List KD) (keys : List K)
    (hash : K → BitVec (g + w) → BitVec w)
    (T : KD → List (CView (g + w) c m w) → List (BitVec g) → List (BitVec g) → Bool) {r : Nat}
    (plan : CPlan (g + w) c m w r) :
    Boot.seedSum dkeys keys w (fun kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        pairWC hash (T kd) ρ plan [] [] [] k pad pad)) =
      mass dkeys (fun kd => pairSumC keys hash (T kd) plan) := by
  unfold Boot.seedSum
  exact mass_congr _ (fun kd => swap_coins' keys (words w) (tapes (coins c m) r)
    (fun ρ k pad => pairWC hash (T kd) ρ plan [] [] [] k pad pad))

/-- Authenticity of the data in the whole pipeline: the broker only at the start, Bob's
reply in the growth session under the adversary's control (T12 and T13 for T10). Model:
`PD.session_secrecy` and `PD.session_forgery_bound` for the initial session, then
`confirm_data_forgery_bound` without a broker; the adversary's strategies in the growth
session and in the data phase depend on the history of the initial session. The bad outcome: in
the initial session Bob accepted a foreign output, or the parties' secrets coincide and Bob
obtained a foreign text or accepted a packet for an extra piece. The fraction of such variants is
at most
`r · bound / dkeys.length + 6r · (1 / 2^(d+v+w) + 1 / 2^w) + r₀ · share₀ / keys₀.length`. -/
theorem boot_confirm_wrong_text_bound (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {share₀ : Nat} (xu₀ : ExactXU keys₀ hash₀ share₀)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share bound : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} {dhash : KD → BitVec d → BitVec v}
    (xu : ExactXU keys hash share) (axu : WC.AXU dkeys dhash bound)
    (big : dkeys.length ≤ bound * 2^v) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan ((d + v) + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) → DataPlan d v) :
    keys₀.length * ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash (useForged dhash (data hist) kd) ρ (plan hist) [] [] [] k pad pad))
          plan₀ +
          ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            PD.forgeW keys₀ hash₀ plan₀))) ≤
      (keys₀.length * (((coins c m).length)^r * ((keys.length * 2^((d + v) + w))^r *
            (r * bound * (keys.length * 2^w * (roundSize ((d + v) + w) m * 2^(d + v))^r)) +
          dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)) +
        (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          ((2^g₀)^r₀ * (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
            (r₀ * share₀)))) *
        (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_total keys₀ hash₀ lin plan₀ incomplete₀ xu₀ fair
    (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
      pairWC hash (useForged dhash (data hist) kd) ρ (plan hist) [] [] [] k pad pad))
    ((keys.length * 2^((d + v) + w))^r * (2^(d + v))^r) _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist => by
      rw [seedSum_pairSumC dkeys keys hash (useForged dhash (data hist)) (plan hist)]
      exact confirm_data_forgery_bound xu axu big (plan hist) (incomplete hist) (data hist))

/-- Secrecy of the data in the whole pipeline: the broker only at the start, Bob's reply
under the adversary's control. The model is the same as in `boot_confirm_wrong_text_bound`;
nothing is required of the data tag hash. On the variants with coinciding secrets, a check fires
on the first series of messages no more often than on the second, with tolerance
`2 · agreedSlack`, plus a term for the variants in which Bob accepted a foreign output in the
initial session. -/
theorem boot_confirm_data_secrecy (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (lin : PD.Linear hash₀) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀) (incomplete₀ : plan₀.Incomplete)
    {dkeys : List KD} {keys : List K} {dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w}
    (fair : Boot.Fair dkeys keys dec) {share : Nat}
    {hash : K → BitVec ((d + v) + w) → BitVec w} (dhash : KD → BitVec d → BitVec v)
    (xu : ExactXU keys hash share) {r : Nat}
    (plan : List (PD.View KH g₀ w₀ m₀) → CPlan ((d + v) + w) c m w r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data0 data1 : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) →
      DataPlan d v)
    (sameAttack : ∀ hist hN, (data0 hist hN).blank = (data1 hist hN).blank)
    (test : List (PD.View KH g₀ w₀ m₀) → List (CView ((d + v) + w) c m w) →
      List (Seen d v) → Bool) :
    (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
        ((2^g₀)^r₀ * Boot.bootW keys₀ hash₀ dec
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC hash
              (fun hN aN bN => test hist hN (useViews dhash (data0 hist) kd hN aN bN))
              ρ (plan hist) [] [] [] k pad pad)) plan₀) ≤
      (keys.length * 2^((d + v) + w))^r * (2^(d + v))^r *
          ((2^g₀)^r₀ * (Boot.bootW keys₀ hash₀ dec
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC hash
                (fun hN aN bN => test hist hN (useViews dhash (data1 hist) kd hN aN bN))
                ρ (plan hist) [] [] [] k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize ((d + v) + w) m)^r *
              PD.forgeW keys₀ hash₀ plan₀)) +
        ((coins c m).length)^r *
            (2 * (dkeys.length * KeyUse.agreedSlack keys share (d + v) w m r)) *
          (PD.roundCount keys₀ g₀ w₀ m₀)^r₀ :=
  Boot.bootstrap_indist keys₀ hash₀ lin plan₀ incomplete₀ fair _ _ _ _ _
    (((coins c m).length)^r * (roundSize ((d + v) + w) m)^r)
    (fun hist kd k pad => by
      have h := mass_mono (tapes (coins c m) r) (fun ρ =>
        pairWC_le' hash
          (fun hN aN bN => test hist hN (useViews dhash (data1 hist) kd hN aN bN))
          ρ (plan hist) k pad pad)
      rw [mass_const, WC.tapes_length] at h
      exact h)
    (fun hist => by
      rw [seedSum_pairSumC dkeys keys hash
          (fun kd hN aN bN => test hist hN (useViews dhash (data0 hist) kd hN aN bN))
          (plan hist),
        seedSum_pairSumC dkeys keys hash
          (fun kd hN aN bN => test hist hN (useViews dhash (data1 hist) kd hN aN bN))
          (plan hist)]
      exact confirm_data_secrecy dkeys dhash xu (plan hist) (incomplete hist)
        (data0 hist) (data1 hist) (sameAttack hist) (test hist))

/-- The whole pipeline without interference, from the initial session to the data, in the model
with a replaced reply. In the growth session the adversary only reads the channels and passes
Bob's replies on as they are; data packets are delivered as they are. Then for every adversary
strategy in the initial session there is no variant in which the parties' secrets coincide and
Bob rejected a packet or obtained a text different from Alice's message. Together with
`Boot.boot_honest_seed` (without interference the initial session always passes and the parties'
secrets coincide) this is correctness of the whole pipeline for every randomness. -/
theorem boot_honest_confirm_use (keys₀ : List KH) (hash₀ : KH → BitVec g₀ → BitVec w₀)
    (dec : Tape (BitVec g₀) r₀ → KD × K × BitVec w) (plan₀ : PD.Plan KH g₀ w₀ m₀ r₀)
    (hash : K → BitVec ((d + v) + w) → BitVec w) (dhash : KD → BitVec d → BitVec v)
    (taps : Tape Bool (m+1)) (xs : List (BitVec d)) (r : Nat) :
    Boot.bootW keys₀ hash₀ dec
      (fun _ kd k pad => mass (tapes (coins c m) r) (fun ρ =>
        pairWC hash
          (fun hN aN bN => useForged dhash (fun _ => relay xs) kd hN aN bN ||
            !(useViews dhash (fun _ => relay xs) kd hN aN bN).all (fun s => s.2))
          ρ (honestPlan ((d + v) + w) taps r) [] [] [] k pad pad)) plan₀ = 0 :=
  Boot.bootW_zero keys₀ hash₀ dec _ plan₀ (fun _ kd k pad => by
    rw [mass_congr _ (fun ρ => honest_pair_zero hash taps _
      (fun hN o => relay_quiet dhash kd xs hN o) r ρ [] [] k pad), mass_const, Nat.mul_zero])

end BootUse

/-! ## Matrix hash -/

/-- A session with confirmation and data with matrix hashes: the message has `d + 1` bits, the
data tag `v` bits, the round tag `w + 1` bits, the confirmation string `c` bits. The adversary
replaces Bob's reply arbitrarily and in each round reads not all channels. Authenticity: Bob
obtains a foreign text or accepts a packet for an extra piece in at most the fraction
`r / 2^v + 6r · ε`. Secrecy: two series of messages are distinguishable by no more than
`12r · ε`. Here `ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`. -/
theorem matrix_confirm_use {d v w c m r : Nat}
    (plan : CPlan (((d+1) + v) + (w+1)) c m (w+1) r) (incomplete : plan.Incomplete)
    (data data' : List (CView (((d+1) + v) + (w+1)) c m (w+1)) → DataPlan (d+1) v)
    (sameAttack : ∀ hN, (data hN).blank = (data' hN).blank)
    (test : List (CView (((d+1) + v) + (w+1)) c m (w+1)) → List (Seen (d+1) v) → Bool) :
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          pairSumC (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
            (useForged bitHash data kd) plan) ≤
      ((coins c m).length)^r *
        (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (r * (2^v)^d * ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(w+1) *
            (roundSize (((d+1) + v) + (w+1)) m * 2^((d+1) + v))^r)) +
        (WC.matrixKeys v (d+1)).length *
          KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
            ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r) ∧
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        mass (WC.matrixKeys v (d+1)) (fun kd =>
          pairSumC (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
            (fun hN aN bN => test hN (useViews bitHash data kd hN aN bN)) plan) ≤
      ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          mass (WC.matrixKeys v (d+1)) (fun kd =>
            pairSumC (WC.matrixKeys (w+1) (((d+1) + v) + (w+1))) bitHash
              (fun hN aN bN => test hN (useViews bitHash data' kd hN aN bN)) plan) +
        ((coins c m).length)^r * (2 * ((WC.matrixKeys v (d+1)).length *
          KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
            ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r)) :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  ⟨confirm_data_forgery_bound (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu
      (Nat.le_of_eq (matrix_exact_xu v d).1) plan incomplete data,
    confirm_data_secrecy (WC.matrixKeys v (d+1)) bitHash
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) plan incomplete data data' sameAttack test⟩

/-- The whole pipeline with matrix hashes, without the caveat about Bob's reply. The broker
takes part only in the initial session (`r₀` rounds, output of `g₀ + 1` bits, check string of
`w₀` bits); its outputs are cut by the `Boot.matrixSeed` decomposition into the data tag hash
key, the round hash key and the first tag mask. Then come the growth session with a confirmation
string of `c` bits and the data; the adversary replaces Bob's reply arbitrarily; the adversary's
strategies depend on the whole previous history; in each round of both sessions it reads not all
channels. Three claims.
First, authenticity: the variants "in the initial session Bob accepted a foreign output, or the
secrets coincide and Bob obtained a foreign text or accepted a packet for an extra piece" are, as
a fraction, at most `r / 2^v + 6r · ε + r₀ / 2^w₀` for `ε = 1 / 2^((d+1)+v+(w+1)) + 1 / 2^(w+1)`.
Second, secrecy: on the variants with coinciding secrets two series of messages are
distinguishable by no more than `12r · ε`, plus a term for a forgery in the initial session.
Third, authenticity of the reply: the variants "the secrets coincide, and Alice continued after a
round rejected by Bob" are, as a fraction, at most `1 / 2^c`; the first two claims say nothing
about what happens after such a round. -/
theorem matrix_whole_system {g₀ w₀ m₀ r₀ d v w c m r : Nat}
    (size : (g₀+1) * r₀ = (v * (d+1) + (w+1) * (((d+1) + v) + (w+1))) + (w+1))
    (plan₀ : PD.Plan (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀ r₀)
    (incomplete₀ : plan₀.Incomplete)
    (plan : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      CPlan (((d+1) + v) + (w+1)) c m (w+1) r)
    (incomplete : ∀ hist, (plan hist).Incomplete)
    (data data' : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (CView (((d+1) + v) + (w+1)) c m (w+1)) → DataPlan (d+1) v)
    (sameAttack : ∀ hist hN, (data hist hN).blank = (data' hist hN).blank)
    (test : List (PD.View (Tape (BitVec w₀) (g₀+1)) (g₀+1) w₀ m₀) →
      List (CView (((d+1) + v) + (w+1)) c m (w+1)) → List (Seen (d+1) v) → Bool) :
    (WC.matrixKeys w₀ (g₀+1)).length *
        (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC bitHash (useForged bitHash (data hist) kd) ρ (plan hist) [] [] [] k pad pad))
            plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀))) ≤
      ((WC.matrixKeys w₀ (g₀+1)).length * (((coins c m).length)^r *
          (((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
              (r * (2^v)^d * ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(w+1) *
                (roundSize (((d+1) + v) + (w+1)) m * 2^((d+1) + v))^r)) +
            (WC.matrixKeys v (d+1)).length *
              KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
                ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r)) +
        ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * (((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
            (r₀ * (2^w₀)^g₀)))) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
          (2^((d+1) + v))^r *
        ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
          (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
            pairWC bitHash
              (fun hN aN bN => test hist hN (useViews bitHash (data hist) kd hN aN bN))
              ρ (plan hist) [] [] [] k pad pad)) plan₀) ≤
      ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length * 2^(((d+1) + v) + (w+1)))^r *
            (2^((d+1) + v))^r *
          ((2^(g₀+1))^r₀ * (Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
            (fun hist kd k pad => mass (tapes (coins c m) r) (fun ρ =>
              pairWC bitHash
                (fun hN aN bN => test hist hN (useViews bitHash (data' hist) kd hN aN bN))
                ρ (plan hist) [] [] [] k pad pad)) plan₀ +
            ((coins c m).length)^r * (roundSize (((d+1) + v) + (w+1)) m)^r *
              PD.forgeW (WC.matrixKeys w₀ (g₀+1)) bitHash plan₀)) +
        ((coins c m).length)^r * (2 * ((WC.matrixKeys v (d+1)).length *
            KeyUse.agreedSlack (WC.matrixKeys (w+1) (((d+1) + v) + (w+1)))
              ((2^(w+1))^(((d+1) + v) + w)) ((d+1) + v) (w+1) m r)) *
          (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ ∧
    2^c * ((2^(g₀+1))^r₀ * Boot.bootW (WC.matrixKeys w₀ (g₀+1)) bitHash (Boot.matrixSeed size)
        (fun hist _ k pad => mass (tapes (coins c m) r) (fun ρ =>
          falseAckW bitHash ρ (plan hist) k pad pad)) plan₀) ≤
      (WC.matrixKeys v (d+1)).length *
          ((WC.matrixKeys (w+1) (((d+1) + v) + (w+1))).length *
            (2^(w+1) * ((coins c m).length * roundSize (((d+1) + v) + (w+1)) m)^r)) *
        (PD.roundCount (WC.matrixKeys w₀ (g₀+1)) (g₀+1) w₀ m₀)^r₀ :=
  have axu : WC.AXU (WC.matrixKeys v (d+1)) (bitHash (w := v) (n := d+1)) ((2^v)^d) :=
    fun msg x ne delta => Nat.le_of_eq ((matrix_exact_xu v d).2 msg x ne delta)
  have lin : PD.Linear (bitHash (w := w₀) (n := g₀+1)) := fun k x y => PD.bitHash_linear k x y
  ⟨boot_confirm_wrong_text_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (matrix_exact_xu w₀ g₀) (Boot.matrixSeed_fair size)
      (matrix_exact_xu (w+1) (((d+1) + v) + w)) axu (Nat.le_of_eq (matrix_exact_xu v d).1)
      plan incomplete data,
    boot_confirm_data_secrecy (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (Boot.matrixSeed_fair size) bitHash (matrix_exact_xu (w+1) (((d+1) + v) + w)) plan
      incomplete data data' sameAttack test,
    boot_false_ack_bound (WC.matrixKeys w₀ (g₀+1)) bitHash lin plan₀ incomplete₀
      (Boot.matrixSeed_fair size) bitHash plan incomplete⟩

/-! ## Boundaries of the assumptions and examples -/

/-- A strategy for the example: Alice's first packet is delivered as it is, and instead of the
second one Bob receives the first one again. -/
def replayPlan {d v : Nat} (x1 x2 : BitVec d) : DataPlan d v :=
  .send x1 (fun p => p) (fun p1 _ => .send x2 (fun _ => p1) (fun _ _ => .done))

/-- Why the key pieces are matched by round number. Suppose Alice has pieces `o2, o1`, and Bob,
after Alice has been stopped, also has an extra piece `o3`. If Bob took pieces from the start of
his list, as in `KeyUse.dataForged`, his slots would shift by one, and a replay of Alice's first
packet would pass in the second slot: Bob would obtain the first message instead of the second,
for any pieces and any hash function. With matching by round number (`shared`) there is no such
shift. -/
theorem misaligned_replay {d v : Nat} (h : BitVec d → BitVec v) (o1 o2 o3 : BitVec (d + v))
    (x1 x2 : BitVec d) (ne : x1 ≠ x2) :
    dataForged h (replayPlan x1 x2) [o2, o1] [o3, o2, o1] = true := by
  have v2 : verify h o2 (sealPacket h o2 x1) = true := KeyUse.verify_seal h o2 x1
  have t2 : (sealPacket h o2 x1).1 ^^^ outOf o2 = x1 := by
    simp [sealPacket, xor_cancel_right]
  show (verify h o3 (sealPacket h o2 x1) &&
        decide ((sealPacket h o2 x1).1 ^^^ outOf o3 ≠ x1) ||
      (verify h o2 (sealPacket h o2 x1) &&
          decide ((sealPacket h o2 x1).1 ^^^ outOf o2 ≠ x2) || false)) = true
  rw [v2, t2]
  simp [ne]

/-- The bound `inject_bound` is attained. An adversary packet for one extra piece passes on
exactly `2^d` pieces out of `2^(d+v)`: in the fraction `1 / 2^v`, whichever packet it chooses.
The protection of an extra piece rests only on its tag mask being unknown to the adversary. -/
theorem inject_one_exact {d v : Nat} (h : BitVec d → BitVec v) (x : BitVec d)
    (deliver : Packet d v → Packet d v) (next : Packet d v → Bool → DataPlan d v) :
    mass (words (d + v)) (fun b =>
      if injectForged h (.send x deliver next) [b] then 1 else 0) = 2^d := by
  have e : ∀ b : BitVec (d + v),
      (if injectForged h (.send x deliver next) [b] = true then 1 else 0) =
        (if verify h b (deliver (0, 0)) = true then 1 else 0) := by
    intro b
    show (if (verify h b (deliver (0, 0)) ||
        injectForged h (next (0, 0) (verify h b (deliver (0, 0)))) []) = true then 1 else 0) = _
    rw [injectForged_nil, Bool.or_false]
  rw [mass_congr _ e, verify_count]


end Confirm
