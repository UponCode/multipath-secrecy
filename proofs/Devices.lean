import Fidelity

set_option autoImplicit false

/-!
# Device memory by names

In `Resume.lean` the ledger `Sys` is kept by places in the lists of the game. An attempt of
Alice that Bob rejected adds two empty places for masks and one for a piece to these lists; an
adversary's own sending that Bob rejected adds nothing. Bob does not distinguish these
two events: in both he sees the name of a mask and a tag that does not match. So he cannot
keep a count of places, and the rule `Resume.step` is not a rule of a device for him. Here the
devices are described the way they can be built.

## Names

A mask is called by a name: `root i` is the initial mask number `i`; `kid x false` and
`kid x true` are the two masks born by an attempt under the mask `x`. The key piece of an
attempt under the mask `x` is called `x`. The name of a new mask and the name of a piece are
computed from the name of the attempt's mask, which goes in the transmission in the open, and
do not depend on what happened earlier or on who sent what.

## Inputs and memory of the devices

* Alice (`LAlice`, `stepA`). Inputs: a command to start an attempt under a name, an answer
  with the name of the attempt and the result of the string comparison, a restart. Persistent
  memory: by mask name — spare, used up, or absent; by piece name — whether the key has been
  issued. Volatile memory: the names of the attempts for which she is waiting for an answer.
* Bob (`LBob`, `stepB`). Inputs: a transmission with a mask name and the result of the tag
  check, a restart. Persistent memory: the same by names. On a rejection Bob only marks the
  mask as used up.

There are no values of masks and pieces in these definitions: the values live in the game. The
results of the string comparison and of the tag check come to a device as input.

## What is proved

* `devices_match_ledger` (`link_init`, `link_step`) — starting from `p` shared masks and for
  any list of events, the memory of both devices under each name shows the same state as the
  ledger of the game under the place of this name; a place that the ledger shows as waiting
  for an answer is counted as empty by Alice, and she keeps the waiting as a list of names.
  The dictionary "place — name" is kept by the description of the game; the devices do not
  use it. Consequences: `same_start`, `same_check`, `same_key`, `chain_masks`.
* `bob_blind`, `cases_bob_same` — Bob's memory after a rejected attempt of Alice and after a
  rejected own sending of the adversary is the same.
* `cases_named` — the two cases from the review: the places of the game differ, the names are
  the same, and after the next honest attempt both parties hold its key and both of its new
  masks under the same names.
* `case_reject_attempt`, `case_reject_stray` — in both cases the parties use this key and
  this mask: the next attempt goes under the new mask, and the packets under both keys are
  accepted.
* `alice_name_once`, `bob_name_once` — for any inputs each device uses the mask under each
  name at most once.
* `mismatch_closes`, `mismatch_final`, `demo_one_sided` — the first mismatch closes the
  waiting of an attempt for good; the issue of a key by Alice does not by itself replenish
  the shared reserve.

What follows from this and what does not. The states of the device memory by names match the
ledger of the game by places (here). The ledger of masks matches the reserve of the game: for
Bob it is an equivalence, for Alice it holds in one direction (`Fidelity.no_slip`,
`chain_masks`). The ledger of pieces is checked against the game for Alice's side at the
moment the key is issued (`Fidelity.no_gap`). For Bob's pieces there is no separate theorem:
in the ledger a piece appears at Bob when Bob accepted the attempt and the mask was present
at his side according to the ledger, and that this coincides with acceptance in the game
follows from the absence of a gap in `Fidelity.no_slip`. For the game, the bounds of
`Resume.lean` are proved. The links are proved separately; there is no single theorem about
the joint run of the devices and the game.

## Assumptions

* An attempt is atomic, as in `Retry.lean`: the command to Alice and the transmission to Bob
  under the same name are one event (`wstep`). Delay of an attempt and substitution of the
  mask name in it are not considered.
* A restart falls into the interval between steps; the write to persistent memory is finished
  before the next action.
* The result of the tag check at Bob and of the string comparison at Alice are those that the
  game gives.

## What is fixed by the types and what is not here

* Memory is a function of the name. How much memory is needed, how to encode the names and
  when used-up ones can be forgotten is not described.
* The event `stray` is an adversary's own sending that Bob rejected. An accepted
  own sending of the adversary ends the game (`Retry.lean`); what the device does after it
  is not described.
* The link `Link` speaks about states (spare, used up, issued), not about values. That the
  values of the parties coincide follows from the game: `case_reject_attempt` and
  `case_reject_stray` show it on two runs, there is no general theorem.
* Which ledger events a move of the game produces can be seen from the definition of the
  moves `caseRunA` and `caseRunB`; this is not stated as a theorem. The names of places for
  these events are checked in `cases_run_named`.
* In `case_reject_stray` the condition "Bob rejected the adversary's own sending" stands in the
  statement: the adversary guesses the tag with probability `1 / 2^w`, and then the game ends
  with a bad outcome.
-/

namespace Retry
namespace Devices

open Confirm.Loss (getAt)
open Retry.Resume
open Retry.Fidelity

/-! ## Names and device memory -/

/-- The name of a mask. `root i` is the initial mask number `i`. `kid x b` is one of the two
masks born by an attempt under the mask `x`: the first for `b = false`, the second for
`b = true`. The key piece given by the attempt under the mask `x` is called by the same name
`x`. The name is computed from what is in the transmission itself (the name of the attempt's
mask) and does not depend on how many transmissions there were before or who sent them. -/
inductive Name where
  | root (i : Nat)
  | kid (parent : Name) (second : Bool)
deriving DecidableEq

/-- The entry under the name `x` is replaced by `val`. -/
def put {α : Type} (f : Name → α) (x : Name) (val : α) : Name → α :=
  fun y => if y = x then val else f y

/-- A new mask is put only into an empty place. -/
def fill : Slot → Slot
  | .off => .spare
  | s => s

/-- A key is issued only into an empty place. -/
def fillK : Hold → Hold
  | .off => .held
  | s => s

/-- Whether the name is in the list. -/
def has (x : Name) : List Name → Bool
  | [] => false
  | y :: l => decide (y = x) || has x l

/-- The list without the name `x`. -/
def drop (x : Name) : List Name → List Name
  | [] => []
  | y :: l => if y = x then drop x l else y :: drop x l

/-- Alice's memory. `masks` and `keys` are persistent memory: by mask name — whether it is
spare, used up, or absent; by piece name — whether the key has been issued. `pend` is volatile
memory: the names of the masks of the attempts for which Alice is waiting for an answer. -/
structure LAlice where
  masks : Name → Slot
  keys : Name → Hold
  pend : List Name

/-- Bob's memory, all persistent: by mask name — whether it is spare, used up, or absent; by
piece name — whether the piece is present. -/
structure LBob where
  masks : Name → Slot
  keys : Name → Hold

/-- What comes to Alice. `start x` is a command to start an attempt under the mask `x`.
`answer x ok` is an answer with the name `x` of the attempt; `ok` says whether the string
matched the string of this attempt. `restart` is a restart. -/
inductive AIn where
  | start (x : Name)
  | answer (x : Name) (ok : Bool)
  | restart

/-- What comes to Bob. `recv x ok` is a transmission under the mask `x`; `ok` says whether
the tag matched when Bob checked it with his mask `x`. An attempt of Alice and an adversary's
own sending look the same to Bob: it is one and the same event. `restart` is a
restart. -/
inductive BIn where
  | recv (x : Name) (ok : Bool)
  | restart

/-- Alice's rules. She starts an attempt only under a spare mask, marks it as used up and
remembers the attempt. An answer refers to the waiting attempt with the same name: it stops
waiting whatever the answer is; if the string matched, Alice puts two new masks under the
names `kid x false` and `kid x true` and issues the key under the name `x`. A restart erases
the waiting attempts. -/
def stepA (a : LAlice) : AIn → LAlice
  | .start x => if a.masks x = .spare then ⟨put a.masks x .used, a.keys, x :: a.pend⟩ else a
  | .answer x ok =>
    if has x a.pend then
      if ok then
        ⟨put (put a.masks (.kid x false) (fill (a.masks (.kid x false)))) (.kid x true)
            (fill (a.masks (.kid x true))),
          put a.keys x (fillK (a.keys x)), drop x a.pend⟩
      else ⟨a.masks, a.keys, drop x a.pend⟩
    else a
  | .restart => ⟨a.masks, a.keys, []⟩

/-- Bob's rules. He checks a transmission only if the mask under its name is spare at his
side, and marks the mask as used up in any outcome. If the tag matched, he puts two new masks
under the names `kid x false` and `kid x true` and a piece under the name `x`. On a rejection
he does nothing more and remembers nothing: his memory does not depend on who sent the
rejected transmission. A restart changes nothing. -/
def stepB (b : LBob) : BIn → LBob
  | .recv x ok =>
    if b.masks x = .spare then
      if ok then
        ⟨put (put (put b.masks x .used) (.kid x false) (fill (b.masks (.kid x false))))
            (.kid x true) (fill (b.masks (.kid x true))),
          put b.keys x (fillK (b.keys x))⟩
      else ⟨put b.masks x .used, b.keys⟩
    else b
  | .restart => b

/-- Alice's start: `p` spare masks with the names `root 0`, …, `root (p - 1)`. -/
def initA (p : Nat) : LAlice :=
  ⟨fun x =>
    match x with
    | .root i => if i < p then .spare else .off
    | .kid _ _ => .off,
    fun _ => .off, []⟩

/-- Bob's start: the same `p` spare masks. -/
def initB (p : Nat) : LBob :=
  ⟨fun x =>
    match x with
    | .root i => if i < p then .spare else .off
    | .kid _ _ => .off,
    fun _ => .off⟩

/-! ## Devices and places of the game -/

/-- Two devices and a dictionary of places. `names` is the name of the mask at each place of
the reserve of the game, `chunks` is the name of the piece at each place of the list of
pieces of the game. The dictionary is kept by whoever describes the game; the devices do not
see it and do not use places. -/
structure World where
  alice : LAlice
  bob : LBob
  names : List Name
  chunks : List Name

/-- The initial names: `root 0`, …, `root (p - 1)`. -/
def roots : Nat → List Name
  | 0 => []
  | p+1 => roots p ++ [.root p]

/-- The start: `p` shared spare masks. -/
def winit (p : Nat) : World := ⟨initA p, initB p, roots p, []⟩

/-- A ledger event of the game as inputs of the devices. An attempt under the place `i` is a
command to Alice under the name of this place and, if Alice started the attempt, a
transmission to Bob under the same name; the dictionary gets two new places for masks and one
for a piece. An adversary's own sending under the place `i` is the same transmission to
Bob under the name of the place, with a tag that does not match; the dictionary does not
change. An answer is an input of Alice. An event is given by a place, so an answer or a
transmission with a name that is not in the dictionary is not played out here; under such a
name the rules `stepA` and `stepB` change nothing: there is no mask under it, and no attempt
under it is waiting. -/
def wstep (u : World) : Ev → World
  | .attempt i acc =>
    match getAt i u.names with
    | some x =>
      if u.alice.masks x = .spare then
        ⟨stepA u.alice (.start x), stepB u.bob (.recv x acc),
          u.names ++ [.kid x false, .kid x true], u.chunks ++ [x]⟩
      else u
    | none => u
  | .confirm i ok =>
    match getAt i u.names with
    | some x => ⟨stepA u.alice (.answer x ok), u.bob, u.names, u.chunks⟩
    | none => u
  | .stray i =>
    match getAt i u.names with
    | some x => ⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩
    | none => u
  | .restartA => ⟨stepA u.alice .restart, u.bob, u.names, u.chunks⟩
  | .restartB => ⟨u.alice, stepB u.bob .restart, u.names, u.chunks⟩

/-- The devices and the dictionary after a list of events. -/
def wrun (u : World) : List Ev → World
  | [] => u
  | e :: es => wrun (wstep u e) es

/-- The state of a mask in the ledger of the game as seen by a device: "waiting" means "off"
for the device. -/
def norm : Slot → Slot
  | .wait => .off
  | s => s

/-- The same for a piece. -/
def normK : Hold → Hold
  | .wait => .off
  | s => s

/-! ## Auxiliary properties -/

section Facts

theorem put_same {α : Type} (f : Name → α) (x : Name) (val : α) : put f x val x = val := by
  unfold put
  rw [ite_eq_left rfl]

theorem put_other {α : Type} (f : Name → α) (x y : Name) (val : α) (h : y ≠ x) :
    put f x val y = f y := by
  unfold put
  rw [ite_eq_right h]

theorem getAt_lt {α : Type} : ∀ (k : Nat) (l : List α) (a : α), getAt k l = some a →
    k < l.length
  | k, [], _, h => by cases k <;> cases h
  | 0, _ :: _, _, _ => Nat.succ_pos _
  | k+1, _ :: l, a, h => Nat.succ_lt_succ (getAt_lt k l a h)

theorem getAt_none {α : Type} : ∀ (k : Nat) (l : List α), getAt k l = none → l.length ≤ k
  | _, [], _ => Nat.zero_le _
  | 0, _ :: _, h => nomatch h
  | k+1, _ :: l, h => Nat.succ_le_succ (getAt_none k l h)

theorem getAt_two {α : Type} (a b : α) : ∀ (k : Nat) (l : List α) (y : α),
    getAt k (l ++ [a, b]) = some y →
      getAt k l = some y ∨ (k = l.length ∧ y = a) ∨ (k = l.length + 1 ∧ y = b)
  | 0, [], y, h => Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 1, [], y, h => Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | k+2, [], _, h => by cases k <;> cases h
  | 0, _ :: _, _, h => Or.inl h
  | k+1, _ :: l, y, h => by
    cases getAt_two a b k l y h with
    | inl e => exact Or.inl e
    | inr e =>
      cases e with
      | inl e => exact Or.inr (Or.inl ⟨congrArg (· + 1) e.1, e.2⟩)
      | inr e => exact Or.inr (Or.inr ⟨congrArg (· + 1) e.1, e.2⟩)

theorem getAt_two0 {α : Type} (a b : α) : ∀ l : List α, getAt l.length (l ++ [a, b]) = some a
  | [] => rfl
  | _ :: l => getAt_two0 a b l

theorem getAt_two1 {α : Type} (a b : α) : ∀ l : List α,
    getAt (l.length + 1) (l ++ [a, b]) = some b
  | [] => rfl
  | _ :: l => getAt_two1 a b l

theorem getAt_one {α : Type} (a : α) : ∀ (k : Nat) (l : List α) (y : α),
    getAt k (l ++ [a]) = some y → getAt k l = some y ∨ (k = l.length ∧ y = a)
  | 0, [], y, h => Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  | k+1, [], _, h => by cases k <;> cases h
  | 0, _ :: _, _, h => Or.inl h
  | k+1, _ :: l, y, h => by
    cases getAt_one a k l y h with
    | inl e => exact Or.inl e
    | inr e => exact Or.inr ⟨congrArg (· + 1) e.1, e.2⟩

theorem norm_spare (x : Slot) (h : norm x = .spare) : x = .spare := by
  cases x
  · cases h
  · rfl
  · cases h
  · cases h

theorem norm_used (x : Slot) (h : norm x = .used) : x = .used := by
  cases x
  · cases h
  · cases h
  · rfl
  · cases h

theorem norm_lapse (x : Slot) : norm (lapse x) = norm x := by
  cases x <;> rfl

theorem normK_lapseK (x : Hold) : normK (lapseK x) = normK x := by
  cases x <;> rfl

theorem burn_id (x : Slot) (h : x ≠ .spare) : burn x = x := by
  cases x
  · rfl
  · exact absurd rfl h
  · rfl
  · rfl

theorem has_drop (x : Name) : ∀ l : List Name, has x (drop x l) = false
  | [] => rfl
  | y :: l => by
    show has x (if y = x then drop x l else y :: drop x l) = false
    by_cases e : y = x
    · rw [ite_eq_left e]
      exact has_drop x l
    · rw [ite_eq_right e]
      show (decide (y = x) || has x (drop x l)) = false
      rw [has_drop x l, decide_eq_false e]
      rfl

theorem stepA_start (a : LAlice) (x : Name) :
    stepA a (.start x) =
      if a.masks x = .spare then ⟨put a.masks x .used, a.keys, x :: a.pend⟩ else a := rfl

theorem stepA_answer (a : LAlice) (x : Name) (ok : Bool) :
    stepA a (.answer x ok) =
      if has x a.pend then
        if ok then
          ⟨put (put a.masks (.kid x false) (fill (a.masks (.kid x false)))) (.kid x true)
              (fill (a.masks (.kid x true))),
            put a.keys x (fillK (a.keys x)), drop x a.pend⟩
        else ⟨a.masks, a.keys, drop x a.pend⟩
      else a := rfl

theorem stepB_recv (b : LBob) (x : Name) (ok : Bool) :
    stepB b (.recv x ok) =
      if b.masks x = .spare then
        if ok then
          ⟨put (put (put b.masks x .used) (.kid x false) (fill (b.masks (.kid x false))))
              (.kid x true) (fill (b.masks (.kid x true))),
            put b.keys x (fillK (b.keys x))⟩
        else ⟨put b.masks x .used, b.keys⟩
      else b := rfl

end Facts

/-! ## The devices make the same decisions as the ledger of the game -/

/-- The waiting attempts of the ledger of the game and the waiting attempts of Alice are the
same: for each ledger entry the mask, the piece and the two new places are called by names
derived from the name of the attempt's mask, and these places and the key of the piece are
still waiting in the ledger. -/
def PendL (masks : List Slot) (keys : List Hold) (names chunks : List Name) :
    List Pend → List Name → Prop
  | [], [] => True
  | e :: l, x :: l' => getAt e.mask names = some x ∧
      getAt e.born names = some (.kid x false) ∧ getAt (e.born + 1) names = some (.kid x true) ∧
      getAt e.chunk chunks = some x ∧ look Slot.off e.born masks = .wait ∧
      look Slot.off (e.born + 1) masks = .wait ∧ look Hold.off e.chunk keys = .wait ∧
      PendL masks keys names chunks l l'
  | _, _ => False

/-- The link between the ledger of the game (by places) and the device memory (by names)
through the dictionary of places. Under each place Bob's memory shows the same state as the
ledger. Alice's memory shows the same with the correction `norm` and `normK`: a place that
waits for an answer in the ledger (`wait`) is counted as empty (`off`) for Alice, and the
waiting is kept in her list of waiting attempts. There is nothing in the memory under names
outside the dictionary; different places correspond to different names; the name of a new
mask appears in the dictionary only after the parent mask is used up; the waiting attempts
are the same. -/
structure Link (s : Sys) (u : World) : Prop where
  lenA : u.names.length = s.alice.masks.length
  lenB : u.names.length = s.bob.masks.length
  lenK : u.chunks.length = s.alice.keys.length
  lenKB : u.chunks.length = s.bob.keys.length
  maskA : ∀ j x, getAt j u.names = some x →
    u.alice.masks x = norm (look Slot.off j s.alice.masks)
  maskB : ∀ j x, getAt j u.names = some x → u.bob.masks x = look Slot.off j s.bob.masks
  offA : ∀ x, (∀ j, getAt j u.names ≠ some x) → u.alice.masks x = .off
  offB : ∀ x, (∀ j, getAt j u.names ≠ some x) → u.bob.masks x = .off
  inj : ∀ j j' x, getAt j u.names = some x → getAt j' u.names = some x → j = j'
  fresh : ∀ j x b, getAt j u.names = some (.kid x b) →
    ∃ j', getAt j' u.names = some x ∧ look Slot.off j' s.alice.masks = .used
  keyA : ∀ n x, getAt n u.chunks = some x →
    u.alice.keys x = normK (look Hold.off n s.alice.keys)
  keyB : ∀ n x, getAt n u.chunks = some x → u.bob.keys x = look Hold.off n s.bob.keys
  koffA : ∀ x, (∀ n, getAt n u.chunks ≠ some x) → u.alice.keys x = .off
  koffB : ∀ x, (∀ n, getAt n u.chunks ≠ some x) → u.bob.keys x = .off
  kinj : ∀ n n' x, getAt n u.chunks = some x → getAt n' u.chunks = some x → n = n'
  kfresh : ∀ n x, getAt n u.chunks = some x →
    ∃ j, getAt j u.names = some x ∧ look Slot.off j s.alice.masks = .used
  pend : PendL s.alice.masks s.alice.keys u.names u.chunks s.alice.pend u.alice.pend

section LinkProofs

theorem pendL_mono (masks masks' : List Slot) (keys keys' : List Hold)
    (names names' chunks chunks' : List Name)
    (hn : ∀ j y, getAt j names = some y → getAt j names' = some y)
    (hc : ∀ n y, getAt n chunks = some y → getAt n chunks' = some y)
    (hm : ∀ j y, getAt j names = some y → look Slot.off j masks = .wait →
      look Slot.off j masks' = .wait)
    (hk : ∀ n y, getAt n chunks = some y → look Hold.off n keys = .wait →
      look Hold.off n keys' = .wait) :
    ∀ (l : List Pend) (l' : List Name), PendL masks keys names chunks l l' →
      PendL masks' keys' names' chunks' l l'
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: l, _ :: l', h =>
    ⟨hn _ _ h.1, hn _ _ h.2.1, hn _ _ h.2.2.1, hc _ _ h.2.2.2.1, hm _ _ h.2.1 h.2.2.2.2.1,
      hm _ _ h.2.2.1 h.2.2.2.2.2.1, hk _ _ h.2.2.2.1 h.2.2.2.2.2.2.1,
      pendL_mono masks masks' keys keys' names names' chunks chunks' hn hc hm hk l l'
        h.2.2.2.2.2.2.2⟩

/-- Entries with names different from `x` do not notice changes under the places
`kid x false`, `kid x true` and under the piece `x`. -/
theorem pendL_avoid (masks masks' : List Slot) (keys keys' : List Hold)
    (names chunks : List Name) (x : Name)
    (hm : ∀ j y, getAt j names = some y → y ≠ .kid x false → y ≠ .kid x true →
      look Slot.off j masks' = look Slot.off j masks)
    (hk : ∀ n y, getAt n chunks = some y → y ≠ x → look Hold.off n keys' = look Hold.off n keys) :
    ∀ (l : List Pend) (l' : List Name), has x l' = false →
      PendL masks keys names chunks l l' → PendL masks' keys' names chunks l l'
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | e :: l, y :: l', hh, h => by
    have hh2 : (decide (y = x) || has x l') = false := hh
    have ne : y ≠ x := by
      intro e'
      rw [decide_eq_true e'] at hh2
      cases hh2
    have hrest : has x l' = false := by
      rw [decide_eq_false ne] at hh2
      exact hh2
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_,
      pendL_avoid masks masks' keys keys' names chunks x hm hk l l' hrest h.2.2.2.2.2.2.2⟩
    · rw [hm _ _ h.2.1 (fun e' => ne (Name.kid.inj e').1) (fun e' => nomatch (Name.kid.inj e').2)]
      exact h.2.2.2.2.1
    · rw [hm _ _ h.2.2.1 (fun e' => nomatch (Name.kid.inj e').2)
        (fun e' => ne (Name.kid.inj e').1)]
      exact h.2.2.2.2.2.1
    · rw [hk _ _ h.2.2.2.1 ne]
      exact h.2.2.2.2.2.2.1

theorem pendL_drop (masks : List Slot) (keys : List Hold) (names chunks : List Name)
    (inj : ∀ j j' x, getAt j names = some x → getAt j' names = some x → j = j') (i : Nat)
    (x : Name) (hx : getAt i names = some x) :
    ∀ (l : List Pend) (l' : List Name), PendL masks keys names chunks l l' →
      PendL masks keys names chunks (dropP i l) (drop x l')
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | e :: l, y :: l', h => by
    show PendL masks keys names chunks (if e.mask = i then dropP i l else e :: dropP i l)
      (if y = x then drop x l' else y :: drop x l')
    by_cases em : e.mask = i
    · have ey : y = x := by
        have h1 := h.1
        rw [em, hx] at h1
        exact (Option.some.inj h1).symm
      rw [ite_eq_left em, ite_eq_left ey]
      exact pendL_drop masks keys names chunks inj i x hx l l' h.2.2.2.2.2.2.2
    · have ey : ¬ y = x := by
        intro e'
        rw [e'] at h
        exact em (inj _ _ x h.1 hx)
      rw [ite_eq_right em, ite_eq_right ey]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        pendL_drop masks keys names chunks inj i x hx l l' h.2.2.2.2.2.2.2⟩

/-- A waiting attempt under the place `i` is in the ledger exactly when Alice is waiting for an
answer under the name of this place. -/
theorem pendL_find (masks : List Slot) (keys : List Hold) (names chunks : List Name)
    (inj : ∀ j j' x, getAt j names = some x → getAt j' names = some x → j = j') (i : Nat)
    (x : Name) (hx : getAt i names = some x) :
    ∀ (l : List Pend) (l' : List Name), PendL masks keys names chunks l l' →
      (findP i l = none ∧ has x l' = false) ∨
        ∃ e, findP i l = some e ∧ has x l' = true ∧ getAt e.born names = some (.kid x false) ∧
          getAt (e.born + 1) names = some (.kid x true) ∧ getAt e.chunk chunks = some x ∧
          look Slot.off e.born masks = .wait ∧ look Slot.off (e.born + 1) masks = .wait ∧
          look Hold.off e.chunk keys = .wait
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | e :: l, y :: l', h => by
    by_cases em : e.mask = i
    · have ey : y = x := by
        have h1 := h.1
        rw [em, hx] at h1
        exact (Option.some.inj h1).symm
      subst ey
      refine Or.inr ⟨e, ?_, ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1⟩
      · show (if e.mask = i then some e else findP i l) = some e
        rw [ite_eq_left em]
      · show (decide (y = y) || has y l') = true
        rw [decide_eq_true rfl]
        rfl
    · have ey : ¬ y = x := by
        intro e'
        rw [e'] at h
        exact em (inj _ _ x h.1 hx)
      have fe : findP i (e :: l) = findP i l := by
        show (if e.mask = i then some e else findP i l) = findP i l
        rw [ite_eq_right em]
      have he : has x (y :: l') = has x l' := by
        show (decide (y = x) || has x l') = has x l'
        rw [decide_eq_false ey]
        rfl
      rw [fe, he]
      exact pendL_find masks keys names chunks inj i x hx l l' h.2.2.2.2.2.2.2

theorem pendL_none (masks : List Slot) (keys : List Hold) (names chunks : List Name) (i : Nat)
    (hx : getAt i names = none) :
    ∀ (l : List Pend) (l' : List Name), PendL masks keys names chunks l l' → findP i l = none
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | e :: l, y :: l', h => by
    show (if e.mask = i then some e else findP i l) = none
    have em : ¬ e.mask = i := by
      intro e'
      have h1 := h.1
      rw [e', hx] at h1
      cases h1
    rw [ite_eq_right em]
    exact pendL_none masks keys names chunks i hx l l' h.2.2.2.2.2.2.2

theorem roots_length : ∀ p : Nat, (roots p).length = p
  | 0 => rfl
  | p+1 => by
    show (roots p ++ [Name.root p]).length = p + 1
    rw [List.length_append, roots_length p]
    rfl

theorem roots_get : ∀ (p j : Nat) (y : Name), getAt j (roots p) = some y →
    y = .root j ∧ j < p
  | 0, j, _, h => by cases j <;> cases h
  | p+1, j, y, h => by
    cases getAt_one (Name.root p) j (roots p) y h with
    | inl e =>
      obtain ⟨e1, e2⟩ := roots_get p j y e
      exact ⟨e1, Nat.lt_succ_of_lt e2⟩
    | inr e =>
      obtain ⟨e1, e2⟩ := e
      rw [roots_length] at e1
      subst e1
      exact ⟨e2, Nat.lt_succ_self _⟩

theorem roots_at : ∀ (p j : Nat), j < p → getAt j (roots p) = some (.root j)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | p+1, j, h => by
    cases Nat.lt_or_ge j p with
    | inl hl => exact getAt_left j (roots p) _ _ (roots_at p j hl)
    | inr hg =>
      have e : j = p := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      have := getAt_end (roots j) (Name.root j)
      rw [roots_length] at this
      exact this

/-- At the start the device memory matches the ledger of the game. -/
theorem link_init (p : Nat) : Link (init p) (winit p) where
  lenA := by
    show (roots p).length = (List.replicate p Slot.spare).length
    rw [roots_length, List.length_replicate]
  lenB := by
    show (roots p).length = (List.replicate p Slot.spare).length
    rw [roots_length, List.length_replicate]
  lenK := rfl
  lenKB := rfl
  maskA := by
    intro j x hx
    obtain ⟨e1, e2⟩ := roots_get p j x hx
    subst e1
    show (if j < p then Slot.spare else Slot.off) =
      norm (look Slot.off j (List.replicate p Slot.spare))
    rw [look_replicate, ite_eq_left e2]
    rfl
  maskB := by
    intro j x hx
    obtain ⟨e1, e2⟩ := roots_get p j x hx
    subst e1
    show (if j < p then Slot.spare else Slot.off) = look Slot.off j (List.replicate p Slot.spare)
    rw [look_replicate, ite_eq_left e2]
  offA := by
    intro x hx
    cases x with
    | root j =>
      show (if j < p then Slot.spare else Slot.off) = Slot.off
      by_cases h : j < p
      · exact absurd (roots_at p j h) (hx j)
      · rw [ite_eq_right h]
    | kid y b => rfl
  offB := by
    intro x hx
    cases x with
    | root j =>
      show (if j < p then Slot.spare else Slot.off) = Slot.off
      by_cases h : j < p
      · exact absurd (roots_at p j h) (hx j)
      · rw [ite_eq_right h]
    | kid y b => rfl
  inj := by
    intro j j' x h1 h2
    have e1 := (roots_get p j x h1).1
    have e2 := (roots_get p j' x h2).1
    rw [e1] at e2
    exact Name.root.inj e2
  fresh := by
    intro j x b hx
    exact nomatch (roots_get p j _ hx).1
  keyA := fun n x hx => by cases n <;> cases hx
  keyB := fun n x hx => by cases n <;> cases hx
  koffA := fun _ _ => rfl
  koffB := fun _ _ => rfl
  kinj := fun n _ x hx => by cases n <;> cases hx
  kfresh := fun n x hx => by cases n <;> cases hx
  pend := trivial

end LinkProofs

section Transitions

theorem wstep_attempt (u : World) (i : Nat) (acc : Bool) :
    wstep u (.attempt i acc) =
      match getAt i u.names with
      | some x =>
        if u.alice.masks x = .spare then
          ⟨stepA u.alice (.start x), stepB u.bob (.recv x acc),
            u.names ++ [.kid x false, .kid x true], u.chunks ++ [x]⟩
        else u
      | none => u := rfl

theorem wstep_confirm (u : World) (i : Nat) (ok : Bool) :
    wstep u (.confirm i ok) =
      match getAt i u.names with
      | some x => ⟨stepA u.alice (.answer x ok), u.bob, u.names, u.chunks⟩
      | none => u := rfl

theorem wstep_stray (u : World) (i : Nat) :
    wstep u (.stray i) =
      match getAt i u.names with
      | some x => ⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩
      | none => u := rfl

theorem link_restartA (s : Sys) (u : World) (L : Link s u) :
    Link (step s .restartA) (wstep u .restartA) where
  lenA := by
    show u.names.length = (s.alice.masks.map lapse).length
    rw [List.length_map]
    exact L.lenA
  lenB := L.lenB
  lenK := by
    show u.chunks.length = (s.alice.keys.map lapseK).length
    rw [List.length_map]
    exact L.lenK
  lenKB := L.lenKB
  maskA := by
    intro j x hx
    show u.alice.masks x = norm (look Slot.off j (s.alice.masks.map lapse))
    rw [look_map Slot.off lapse rfl, norm_lapse]
    exact L.maskA j x hx
  maskB := L.maskB
  offA := L.offA
  offB := L.offB
  inj := L.inj
  fresh := by
    intro j x b hx
    obtain ⟨j', h1, h2⟩ := L.fresh j x b hx
    refine ⟨j', h1, ?_⟩
    show look Slot.off j' (s.alice.masks.map lapse) = .used
    rw [look_map Slot.off lapse rfl, h2]
    rfl
  keyA := by
    intro n x hx
    show u.alice.keys x = normK (look Hold.off n (s.alice.keys.map lapseK))
    rw [look_map Hold.off lapseK rfl, normK_lapseK]
    exact L.keyA n x hx
  keyB := L.keyB
  koffA := L.koffA
  koffB := L.koffB
  kinj := L.kinj
  kfresh := by
    intro n x hx
    obtain ⟨j', h1, h2⟩ := L.kfresh n x hx
    refine ⟨j', h1, ?_⟩
    show look Slot.off j' (s.alice.masks.map lapse) = .used
    rw [look_map Slot.off lapse rfl, h2]
    rfl
  pend := trivial

theorem link_stray (s : Sys) (u : World) (L : Link s u) (i : Nat) :
    Link (step s (.stray i)) (wstep u (.stray i)) := by
  have gB : ∀ j, look Slot.off j (upd burn i s.bob.masks) =
      if j = i then burn (look Slot.off j s.bob.masks) else look Slot.off j s.bob.masks :=
    fun j => look_upd Slot.off burn rfl i j _
  have lB : u.names.length = (upd burn i s.bob.masks).length := by
    rw [upd_length]
    exact L.lenB
  rw [wstep_stray]
  cases hx : getAt i u.names with
  | none =>
    show Link ⟨s.alice, ⟨upd burn i s.bob.masks, s.bob.keys⟩, s.tries⟩ u
    refine { L with lenB := lB, maskB := ?_ }
    intro j x hj
    show u.bob.masks x = look Slot.off j (upd burn i s.bob.masks)
    rw [gB]
    have ne : ¬ j = i := by
      intro e
      rw [e, hx] at hj
      cases hj
    rw [ite_eq_right ne]
    exact L.maskB j x hj
  | some x =>
    have bx : u.bob.masks x = look Slot.off i s.bob.masks := L.maskB i x hx
    by_cases hs : u.bob.masks x = .spare
    · have hb : stepB u.bob (.recv x false) = ⟨put u.bob.masks x .used, u.bob.keys⟩ := by
        rw [stepB_recv, ite_eq_left hs]
        rfl
      show Link ⟨s.alice, ⟨upd burn i s.bob.masks, s.bob.keys⟩, s.tries⟩
        ⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩
      rw [hb]
      refine { L with lenB := lB, maskB := ?_, offB := ?_ }
      · intro j y hj
        show put u.bob.masks x .used y = look Slot.off j (upd burn i s.bob.masks)
        rw [gB]
        by_cases e : j = i
        · have ey : y = x := by
            rw [e, hx] at hj
            exact (Option.some.inj hj).symm
          rw [ite_eq_left e, ey, put_same, e, ← bx, hs]
          rfl
        · have ey : y ≠ x := fun ey => e (L.inj j i x (by rw [← ey]; exact hj) hx)
          rw [ite_eq_right e, put_other _ _ _ _ ey]
          exact L.maskB j y hj
      · intro y hy
        show put u.bob.masks x .used y = .off
        rw [put_other _ _ _ _ (fun ey => hy i (by rw [ey]; exact hx))]
        exact L.offB y hy
    · have hb : stepB u.bob (.recv x false) = u.bob := by
        rw [stepB_recv, ite_eq_right hs]
      show Link ⟨s.alice, ⟨upd burn i s.bob.masks, s.bob.keys⟩, s.tries⟩
        ⟨u.alice, stepB u.bob (.recv x false), u.names, u.chunks⟩
      rw [hb]
      refine { L with lenB := lB, maskB := ?_ }
      intro j y hj
      show u.bob.masks y = look Slot.off j (upd burn i s.bob.masks)
      rw [gB]
      by_cases e : j = i
      · rw [ite_eq_left e, e, burn_id _ (fun h => hs (bx.trans h))]
        rw [e] at hj
        exact L.maskB i y hj
      · rw [ite_eq_right e]
        exact L.maskB j y hj

theorem link_confirm (s : Sys) (u : World) (L : Link s u) (i : Nat) (ok : Bool) :
    Link (step s (.confirm i ok)) (wstep u (.confirm i ok)) := by
  rw [wstep_confirm]
  cases hx : getAt i u.names with
  | none =>
    rw [stale_ignored s i ok (pendL_none _ _ _ _ i hx _ _ L.pend)]
    exact L
  | some x =>
    show Link _ ⟨stepA u.alice (.answer x ok), u.bob, u.names, u.chunks⟩
    cases pendL_find _ _ _ _ L.inj i x hx _ _ L.pend with
    | inl hn =>
      have ha : stepA u.alice (.answer x ok) = u.alice := by
        rw [stepA_answer, hn.2]
        rfl
      rw [stale_ignored s i ok hn.1, ha]
      exact L
    | inr hf =>
      obtain ⟨e, he, hh, hb0, hb1, hc, w0, w1, wk⟩ := hf
      have a0 : u.alice.masks (.kid x false) = .off := by
        rw [L.maskA _ _ hb0, w0]
        rfl
      have a1 : u.alice.masks (.kid x true) = .off := by
        rw [L.maskA _ _ hb1, w1]
        rfl
      have ak : u.alice.keys x = .off := by
        rw [L.keyA _ _ hc, wk]
        rfl
      have pd : ∀ (masks' : List Slot) (keys' : List Hold),
          (∀ j y, getAt j u.names = some y → y ≠ .kid x false → y ≠ .kid x true →
            look Slot.off j masks' = look Slot.off j s.alice.masks) →
          (∀ n y, getAt n u.chunks = some y → y ≠ x →
            look Hold.off n keys' = look Hold.off n s.alice.keys) →
          PendL masks' keys' u.names u.chunks (dropP i s.alice.pend) (drop x u.alice.pend) :=
        fun masks' keys' hm hk =>
          pendL_avoid _ masks' _ keys' _ _ x hm hk _ _ (has_drop x _)
            (pendL_drop _ _ _ _ L.inj i x hx _ _ L.pend)
      rw [step_confirm, he]
      cases ok with
      | false =>
        have ha : stepA u.alice (.answer x false) =
            ⟨u.alice.masks, u.alice.keys, drop x u.alice.pend⟩ := by
          rw [stepA_answer, hh]
          rfl
        rw [ha]
        have gA : ∀ j, look Slot.off j (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) =
            if j = e.born + 1 ∨ j = e.born then lapse (look Slot.off j s.alice.masks)
            else look Slot.off j s.alice.masks := fun j => look_upd_pair Slot.off lapse rfl _ j _
        have gK : ∀ n, look Hold.off n (upd lapseK e.chunk s.alice.keys) =
            if n = e.chunk then lapseK (look Hold.off n s.alice.keys)
            else look Hold.off n s.alice.keys := fun n => look_upd Hold.off lapseK rfl _ n _
        show Link ⟨⟨upd lapse (e.born + 1) (upd lapse e.born s.alice.masks),
          upd lapseK e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩
          ⟨⟨u.alice.masks, u.alice.keys, drop x u.alice.pend⟩, u.bob, u.names, u.chunks⟩
        refine { L with
          lenA := ?_
          lenK := ?_
          maskA := ?_
          fresh := ?_
          keyA := ?_
          kfresh := ?_
          pend := ?_ }
        · show u.names.length = (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)).length
          rw [upd_length, upd_length]
          exact L.lenA
        · show u.chunks.length = (upd lapseK e.chunk s.alice.keys).length
          rw [upd_length]
          exact L.lenK
        · intro j y hj
          show u.alice.masks y = norm (look Slot.off j _)
          rw [gA]
          split
          · rw [norm_lapse]
            exact L.maskA j y hj
          · exact L.maskA j y hj
        · intro j y b hj
          obtain ⟨j', h1, h2⟩ := L.fresh j y b hj
          refine ⟨j', h1, ?_⟩
          show look Slot.off j' (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) = .used
          rw [gA, h2]
          split <;> rfl
        · intro n y hn
          show u.alice.keys y = normK (look Hold.off n _)
          rw [gK]
          split
          · rw [normK_lapseK]
            exact L.keyA n y hn
          · exact L.keyA n y hn
        · intro n y hn
          obtain ⟨j', h1, h2⟩ := L.kfresh n y hn
          refine ⟨j', h1, ?_⟩
          show look Slot.off j' (upd lapse (e.born + 1) (upd lapse e.born s.alice.masks)) = .used
          rw [gA, h2]
          split <;> rfl
        · refine pd _ _ ?_ ?_
          · intro j y hj n0 n1
            rw [gA]
            have c : ¬ (j = e.born + 1 ∨ j = e.born) := by
              intro c
              cases c with
              | inl c =>
                rw [c, hb1] at hj
                exact n1 (Option.some.inj hj).symm
              | inr c =>
                rw [c, hb0] at hj
                exact n0 (Option.some.inj hj).symm
            rw [ite_eq_right c]
          · intro n y hn ne
            rw [gK]
            have c : ¬ n = e.chunk := by
              intro c
              rw [c, hc] at hn
              exact ne (Option.some.inj hn).symm
            rw [ite_eq_right c]
      | true =>
        have ha : stepA u.alice (.answer x true) =
            ⟨put (put u.alice.masks (.kid x false) .spare) (.kid x true) .spare,
              put u.alice.keys x .held, drop x u.alice.pend⟩ := by
          rw [stepA_answer, hh, a0, a1, ak]
          rfl
        rw [ha]
        have gA : ∀ j, look Slot.off j (upd grant (e.born + 1) (upd grant e.born s.alice.masks)) =
            if j = e.born + 1 ∨ j = e.born then grant (look Slot.off j s.alice.masks)
            else look Slot.off j s.alice.masks := fun j => look_upd_pair Slot.off grant rfl _ j _
        have gK : ∀ n, look Hold.off n (upd issue e.chunk s.alice.keys) =
            if n = e.chunk then issue (look Hold.off n s.alice.keys)
            else look Hold.off n s.alice.keys := fun n => look_upd Hold.off issue rfl _ n _
        have k01 : Name.kid x false ≠ Name.kid x true :=
          fun e' => nomatch (Name.kid.inj e').2
        show Link ⟨⟨upd grant (e.born + 1) (upd grant e.born s.alice.masks),
          upd issue e.chunk s.alice.keys, dropP i s.alice.pend⟩, s.bob, s.tries⟩
          ⟨⟨put (put u.alice.masks (.kid x false) .spare) (.kid x true) .spare,
            put u.alice.keys x .held, drop x u.alice.pend⟩, u.bob, u.names, u.chunks⟩
        refine { L with
          lenA := ?_
          lenK := ?_
          maskA := ?_
          offA := ?_
          fresh := ?_
          keyA := ?_
          koffA := ?_
          kfresh := ?_
          pend := ?_ }
        · show u.names.length = (upd grant (e.born + 1) (upd grant e.born s.alice.masks)).length
          rw [upd_length, upd_length]
          exact L.lenA
        · show u.chunks.length = (upd issue e.chunk s.alice.keys).length
          rw [upd_length]
          exact L.lenK
        · intro j y hj
          show put (put u.alice.masks (.kid x false) .spare) (.kid x true) .spare y =
            norm (look Slot.off j _)
          rw [gA]
          by_cases c1 : j = e.born + 1
          · have ey : y = .kid x true := by
              rw [c1, hb1] at hj
              exact (Option.some.inj hj).symm
            rw [ite_eq_left (Or.inl c1), ey, put_same, c1, w1]
            rfl
          · by_cases c0 : j = e.born
            · have ey : y = .kid x false := by
                rw [c0, hb0] at hj
                exact (Option.some.inj hj).symm
              rw [ite_eq_left (Or.inr c0), ey, put_other _ _ _ _ k01, put_same, c0, w0]
              rfl
            · have n1 : y ≠ .kid x true := fun ey => c1 (L.inj j _ _ (by rw [← ey]; exact hj) hb1)
              have n0 : y ≠ .kid x false := fun ey => c0 (L.inj j _ _ (by rw [← ey]; exact hj) hb0)
              rw [ite_eq_right (fun c => c.elim c1 c0), put_other _ _ _ _ n1,
                put_other _ _ _ _ n0]
              exact L.maskA j y hj
        · intro y hy
          show put (put u.alice.masks (.kid x false) .spare) (.kid x true) .spare y = .off
          rw [put_other _ _ _ _ (fun ey => hy _ (by rw [ey]; exact hb1)),
            put_other _ _ _ _ (fun ey => hy _ (by rw [ey]; exact hb0))]
          exact L.offA y hy
        · intro j y b hj
          obtain ⟨j', h1, h2⟩ := L.fresh j y b hj
          refine ⟨j', h1, ?_⟩
          show look Slot.off j' (upd grant (e.born + 1) (upd grant e.born s.alice.masks)) = .used
          rw [gA, h2]
          split <;> rfl
        · intro n y hn
          show put u.alice.keys x .held y = normK (look Hold.off n _)
          rw [gK]
          by_cases c : n = e.chunk
          · have ey : y = x := by
              rw [c, hc] at hn
              exact (Option.some.inj hn).symm
            rw [ite_eq_left c, ey, put_same, c, wk]
            rfl
          · have ne : y ≠ x := fun ey => c (L.kinj n _ _ (by rw [← ey]; exact hn) hc)
            rw [ite_eq_right c, put_other _ _ _ _ ne]
            exact L.keyA n y hn
        · intro y hy
          show put u.alice.keys x .held y = .off
          rw [put_other _ _ _ _ (fun ey => hy _ (by rw [ey]; exact hc))]
          exact L.koffA y hy
        · intro n y hn
          obtain ⟨j', h1, h2⟩ := L.kfresh n y hn
          refine ⟨j', h1, ?_⟩
          show look Slot.off j' (upd grant (e.born + 1) (upd grant e.born s.alice.masks)) = .used
          rw [gA, h2]
          split <;> rfl
        · refine pd _ _ ?_ ?_
          · intro j y hj n0 n1
            rw [gA]
            have c : ¬ (j = e.born + 1 ∨ j = e.born) := by
              intro c
              cases c with
              | inl c =>
                rw [c, hb1] at hj
                exact n1 (Option.some.inj hj).symm
              | inr c =>
                rw [c, hb0] at hj
                exact n0 (Option.some.inj hj).symm
            rw [ite_eq_right c]
          · intro n y hn ne
            rw [gK]
            have c : ¬ n = e.chunk := by
              intro c
              rw [c, hc] at hn
              exact ne (Option.some.inj hn).symm
            rw [ite_eq_right c]

end Transitions

section Attempt

theorem link_attempt (s : Sys) (u : World) (L : Link s u) (i : Nat) (acc : Bool) :
    Link (step s (.attempt i acc)) (wstep u (.attempt i acc)) := by
  rw [wstep_attempt]
  cases hx : getAt i u.names with
  | none =>
    have hs : step s (.attempt i acc) = s := by
      rw [step_attempt, ite_eq_right]
      rw [look_ge Slot.off i _ (by rw [← L.lenA]; exact getAt_none i _ hx)]
      exact fun e => (nomatch e)
    rw [hs]
    exact L
  | some x =>
    show Link _ (if u.alice.masks x = .spare then _ else u)
    by_cases sp : u.alice.masks x = .spare
    · rw [ite_eq_left sp]
      have gsp : look Slot.off i s.alice.masks = .spare :=
        norm_spare _ ((L.maskA i x hx).symm.trans sp)
      have nk : ∀ j b, getAt j u.names ≠ some (.kid x b) := by
        intro j b hj
        obtain ⟨j', h1, h2⟩ := L.fresh j x b hj
        have e : j' = i := L.inj j' i x h1 hx
        rw [e, gsp] at h2
        cases h2
      have nc : ∀ n, getAt n u.chunks ≠ some x := by
        intro n hn
        obtain ⟨j', h1, h2⟩ := L.kfresh n x hn
        have e : j' = i := L.inj j' i x h1 hx
        rw [e, gsp] at h2
        cases h2
      have kx : ∀ b, Name.kid x b ≠ x := fun b e => nk i b (by rw [e]; exact hx)
      have k01 : Name.kid x false ≠ Name.kid x true := fun e' => nomatch (Name.kid.inj e').2
      have bx : u.bob.masks x = look Slot.off i s.bob.masks := L.maskB i x hx
      have bh : bobHas s i = decide (u.bob.masks x = .spare) := by
        show decide (look Slot.off i s.bob.masks = .spare) = _
        rw [bx]
      have am0 : u.alice.masks (.kid x false) = .off := L.offA _ (fun j => nk j false)
      have am1 : u.alice.masks (.kid x true) = .off := L.offA _ (fun j => nk j true)
      have bm0 : u.bob.masks (.kid x false) = .off := L.offB _ (fun j => nk j false)
      have bm1 : u.bob.masks (.kid x true) = .off := L.offB _ (fun j => nk j true)
      have akx : u.alice.keys x = .off := L.koffA x nc
      have bkx : u.bob.keys x = .off := L.koffB x nc
      have hA : stepA u.alice (.start x) =
          ⟨put u.alice.masks x .used, u.alice.keys, x :: u.alice.pend⟩ := by
        rw [stepA_start, ite_eq_left sp]
      have hBm : ∀ y, y ≠ .kid x false → y ≠ .kid x true →
          (stepB u.bob (.recv x acc)).masks y =
            if y = x then burn (u.bob.masks x) else u.bob.masks y := by
        intro y n0 n1
        rw [stepB_recv]
        by_cases hs : u.bob.masks x = .spare
        · rw [ite_eq_left hs]
          cases acc with
          | true =>
            show put (put (put u.bob.masks x .used) (.kid x false) _) (.kid x true) _ y = _
            rw [put_other _ _ _ _ n1, put_other _ _ _ _ n0]
            by_cases ey : y = x
            · rw [ite_eq_left ey, ey, put_same, hs]
              rfl
            · rw [ite_eq_right ey, put_other _ _ _ _ ey]
          | false =>
            show put u.bob.masks x .used y = _
            by_cases ey : y = x
            · rw [ite_eq_left ey, ey, put_same, hs]
              rfl
            · rw [ite_eq_right ey, put_other _ _ _ _ ey]
        · rw [ite_eq_right hs]
          by_cases ey : y = x
          · rw [ite_eq_left ey, ey, burn_id _ hs]
          · rw [ite_eq_right ey]
      have hBk : ∀ b, (stepB u.bob (.recv x acc)).masks (.kid x b) =
          fresh (acc && decide (u.bob.masks x = .spare)) := by
        intro b
        rw [stepB_recv]
        by_cases hs : u.bob.masks x = .spare
        · rw [ite_eq_left hs, decide_eq_true hs]
          cases acc with
          | true =>
            show put (put (put u.bob.masks x .used) (.kid x false)
              (fill (u.bob.masks (.kid x false)))) (.kid x true)
              (fill (u.bob.masks (.kid x true))) (.kid x b) = .spare
            rw [bm0, bm1]
            cases b with
            | true =>
              rw [put_same]
              rfl
            | false =>
              rw [put_other _ _ _ _ k01, put_same]
              rfl
          | false =>
            show put u.bob.masks x .used (.kid x b) = .off
            rw [put_other _ _ _ _ (kx b)]
            cases b
            · exact bm0
            · exact bm1
        · rw [ite_eq_right hs, decide_eq_false hs, Bool.and_false]
          cases b
          · exact bm0
          · exact bm1
      have hBkeys : ∀ y, y ≠ x → (stepB u.bob (.recv x acc)).keys y = u.bob.keys y := by
        intro y ne
        rw [stepB_recv]
        by_cases hs : u.bob.masks x = .spare
        · rw [ite_eq_left hs]
          cases acc with
          | true =>
            show put u.bob.keys x _ y = _
            rw [put_other _ _ _ _ ne]
          | false => rfl
        · rw [ite_eq_right hs]
      have hBkx : (stepB u.bob (.recv x acc)).keys x =
          if (acc && decide (u.bob.masks x = .spare)) = true then Hold.held else Hold.off := by
        rw [stepB_recv]
        by_cases hs : u.bob.masks x = .spare
        · rw [ite_eq_left hs, decide_eq_true hs]
          cases acc with
          | true =>
            show put u.bob.keys x (fillK (u.bob.keys x)) x = _
            rw [put_same, bkx]
            rfl
          | false => exact bkx
        · rw [ite_eq_right hs, decide_eq_false hs, Bool.and_false]
          exact bkx
      have e1 : step s (.attempt i acc) =
          ⟨⟨upd burn i s.alice.masks ++ [.wait, .wait], s.alice.keys ++ [.wait],
              ⟨i, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend⟩,
            ⟨upd burn i s.bob.masks ++ [fresh (acc && decide (u.bob.masks x = .spare)),
                fresh (acc && decide (u.bob.masks x = .spare))],
              s.bob.keys ++ [if (acc && decide (u.bob.masks x = .spare)) = true then .held
                else .off]⟩,
            s.tries ++ [i]⟩ := by
        rw [step_attempt, ite_eq_left gsp, bh]
      rw [e1, hA]
      have lA : u.names.length = (upd burn i s.alice.masks).length := by
        rw [upd_length]
        exact L.lenA
      have lB : u.names.length = (upd burn i s.bob.masks).length := by
        rw [upd_length]
        exact L.lenB
      have gA : ∀ j, j < u.names.length →
          look Slot.off j (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) =
            if j = i then burn (look Slot.off j s.alice.masks)
            else look Slot.off j s.alice.masks := by
        intro j hj
        rw [look_append Slot.off j _ _ (by rw [← lA]; exact hj), look_upd Slot.off burn rfl]
      have gB : ∀ (a b : Slot) j, j < u.names.length →
          look Slot.off j (upd burn i s.bob.masks ++ [a, b]) =
            if j = i then burn (look Slot.off j s.bob.masks)
            else look Slot.off j s.bob.masks := by
        intro a b j hj
        rw [look_append Slot.off j _ _ (by rw [← lB]; exact hj), look_upd Slot.off burn rfl]
      have usedKeep : ∀ j, j < u.names.length → look Slot.off j s.alice.masks = .used →
          look Slot.off j (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) = .used := by
        intro j hj hu
        rw [gA j hj, hu]
        split <;> rfl
      have ilt : i < u.names.length := getAt_lt i _ _ hx
      have usedI : look Slot.off i (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) =
          .used := by
        rw [gA i ilt, ite_eq_left rfl, gsp]
        rfl
      exact
        { lenA := by
            show (u.names ++ [Name.kid x false, Name.kid x true]).length =
              (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]).length
            rw [List.length_append, List.length_append, lA]
            rfl
          lenB := by
            show (u.names ++ [Name.kid x false, Name.kid x true]).length =
              (upd burn i s.bob.masks ++ [_, _]).length
            rw [List.length_append, List.length_append, lB]
            rfl
          lenK := by
            show (u.chunks ++ [x]).length = (s.alice.keys ++ [Hold.wait]).length
            rw [List.length_append, List.length_append, L.lenK]
            rfl
          lenKB := by
            show (u.chunks ++ [x]).length = (s.bob.keys ++ [_]).length
            rw [List.length_append, List.length_append, L.lenKB]
            rfl
          maskA := by
            intro j y hj
            show put u.alice.masks x .used y = norm (look Slot.off j _)
            cases getAt_two _ _ j u.names y hj with
            | inl ho =>
              rw [gA j (getAt_lt j _ _ ho)]
              by_cases e : j = i
              · have ey : y = x := by
                  rw [e, hx] at ho
                  exact (Option.some.inj ho).symm
                rw [ite_eq_left e, ey, put_same, e, gsp]
                rfl
              · have ey : y ≠ x := fun ey => e (L.inj j i x (by rw [← ey]; exact ho) hx)
                rw [ite_eq_right e, put_other _ _ _ _ ey]
                exact L.maskA j y ho
            | inr hn =>
              cases hn with
              | inl hn =>
                rw [hn.2, put_other _ _ _ _ (kx false),
                  look_len0 Slot.off _ _ j _ (hn.1.trans lA), am0]
                rfl
              | inr hn =>
                rw [hn.2, put_other _ _ _ _ (kx true),
                  look_len1 Slot.off _ _ j _ (hn.1.trans (congrArg (· + 1) lA)), am1]
                rfl
          maskB := by
            intro j y hj
            show (stepB u.bob (.recv x acc)).masks y = look Slot.off j _
            cases getAt_two _ _ j u.names y hj with
            | inl ho =>
              have n0 : y ≠ .kid x false := fun ey => nk j false (by rw [← ey]; exact ho)
              have n1 : y ≠ .kid x true := fun ey => nk j true (by rw [← ey]; exact ho)
              rw [gB _ _ j (getAt_lt j _ _ ho), hBm y n0 n1]
              by_cases e : j = i
              · have ey : y = x := by
                  rw [e, hx] at ho
                  exact (Option.some.inj ho).symm
                rw [ite_eq_left e, ite_eq_left ey, bx, e]
              · have ey : y ≠ x := fun ey => e (L.inj j i x (by rw [← ey]; exact ho) hx)
                rw [ite_eq_right e, ite_eq_right ey]
                exact L.maskB j y ho
            | inr hn =>
              cases hn with
              | inl hn =>
                rw [hn.2, hBk false, look_len0 Slot.off _ _ j _ (hn.1.trans lB)]
              | inr hn =>
                rw [hn.2, hBk true,
                  look_len1 Slot.off _ _ j _ (hn.1.trans (congrArg (· + 1) lB))]
          offA := by
            intro y hy
            show put u.alice.masks x .used y = .off
            rw [put_other _ _ _ _ (fun ey => hy i (by rw [ey]; exact getAt_left i _ _ _ hx))]
            exact L.offA y (fun j hj => hy j (getAt_left j _ _ _ hj))
          offB := by
            intro y hy
            show (stepB u.bob (.recv x acc)).masks y = .off
            have n0 : y ≠ .kid x false := fun ey => hy _ (by rw [ey]; exact getAt_two0 _ _ _)
            have n1 : y ≠ .kid x true := fun ey => hy _ (by rw [ey]; exact getAt_two1 _ _ _)
            have ne : y ≠ x := fun ey => hy i (by rw [ey]; exact getAt_left i _ _ _ hx)
            rw [hBm y n0 n1, ite_eq_right ne]
            exact L.offB y (fun j hj => hy j (getAt_left j _ _ _ hj))
          inj := by
            intro j j' y h1 h2
            cases getAt_two _ _ j u.names y h1 with
            | inl o1 =>
              cases getAt_two _ _ j' u.names y h2 with
              | inl o2 => exact L.inj j j' y o1 o2
              | inr n2 =>
                cases n2 with
                | inl n2 => exact absurd (by rw [← n2.2]; exact o1) (nk j false)
                | inr n2 => exact absurd (by rw [← n2.2]; exact o1) (nk j true)
            | inr n1 =>
              cases getAt_two _ _ j' u.names y h2 with
              | inl o2 =>
                cases n1 with
                | inl n1 => exact absurd (by rw [← n1.2]; exact o2) (nk j' false)
                | inr n1 => exact absurd (by rw [← n1.2]; exact o2) (nk j' true)
              | inr n2 =>
                cases n1 with
                | inl n1 =>
                  cases n2 with
                  | inl n2 => rw [n1.1, n2.1]
                  | inr n2 => exact absurd (n1.2.symm.trans n2.2) k01
                | inr n1 =>
                  cases n2 with
                  | inl n2 => exact absurd (n2.2.symm.trans n1.2) k01
                  | inr n2 => rw [n1.1, n2.1]
          fresh := by
            intro j y b hj
            show ∃ j', getAt j' (u.names ++ [Name.kid x false, Name.kid x true]) = some y ∧
              look Slot.off j' (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) = .used
            cases getAt_two _ _ j u.names _ hj with
            | inl ho =>
              obtain ⟨j', h1, h2⟩ := L.fresh j y b ho
              exact ⟨j', getAt_left j' _ _ _ h1, usedKeep j' (getAt_lt j' _ _ h1) h2⟩
            | inr hn =>
              have ey : y = x := by
                cases hn with
                | inl hn => exact (Name.kid.inj hn.2).1
                | inr hn => exact (Name.kid.inj hn.2).1
              rw [ey]
              exact ⟨i, getAt_left i _ _ _ hx, usedI⟩
          keyA := by
            intro n y hn
            show u.alice.keys y = normK (look Hold.off n (s.alice.keys ++ [Hold.wait]))
            cases getAt_one _ n u.chunks y hn with
            | inl ho =>
              rw [look_append Hold.off n _ _ (by rw [← L.lenK]; exact getAt_lt n _ _ ho)]
              exact L.keyA n y ho
            | inr hn =>
              rw [hn.2, look_snoc Hold.off _ n _ (hn.1.trans L.lenK), akx]
              rfl
          keyB := by
            intro n y hn
            show (stepB u.bob (.recv x acc)).keys y = look Hold.off n (s.bob.keys ++ [_])
            cases getAt_one _ n u.chunks y hn with
            | inl ho =>
              have ne : y ≠ x := fun ey => nc n (by rw [← ey]; exact ho)
              rw [hBkeys y ne,
                look_append Hold.off n _ _ (by rw [← L.lenKB]; exact getAt_lt n _ _ ho)]
              exact L.keyB n y ho
            | inr hn =>
              rw [hn.2, hBkx, look_snoc Hold.off _ n _ (hn.1.trans L.lenKB)]
          koffA := by
            intro y hy
            exact L.koffA y (fun n hn => hy n (getAt_left n _ _ _ hn))
          koffB := by
            intro y hy
            show (stepB u.bob (.recv x acc)).keys y = .off
            have ne : y ≠ x := fun ey => hy _ (by rw [ey]; exact getAt_end _ _)
            rw [hBkeys y ne]
            exact L.koffB y (fun n hn => hy n (getAt_left n _ _ _ hn))
          kinj := by
            intro n n' y h1 h2
            cases getAt_one _ n u.chunks y h1 with
            | inl o1 =>
              cases getAt_one _ n' u.chunks y h2 with
              | inl o2 => exact L.kinj n n' y o1 o2
              | inr n2 => exact absurd (by rw [← n2.2]; exact o1) (nc n)
            | inr n1 =>
              cases getAt_one _ n' u.chunks y h2 with
              | inl o2 => exact absurd (by rw [← n1.2]; exact o2) (nc n')
              | inr n2 => rw [n1.1, n2.1]
          kfresh := by
            intro n y hn
            show ∃ j, getAt j (u.names ++ [Name.kid x false, Name.kid x true]) = some y ∧
              look Slot.off j (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait]) = .used
            cases getAt_one _ n u.chunks y hn with
            | inl ho =>
              obtain ⟨j', h1, h2⟩ := L.kfresh n y ho
              exact ⟨j', getAt_left j' _ _ _ h1, usedKeep j' (getAt_lt j' _ _ h1) h2⟩
            | inr hn =>
              rw [hn.2]
              exact ⟨i, getAt_left i _ _ _ hx, usedI⟩
          pend := by
            show PendL (upd burn i s.alice.masks ++ [Slot.wait, Slot.wait])
              (s.alice.keys ++ [Hold.wait]) (u.names ++ [Name.kid x false, Name.kid x true])
              (u.chunks ++ [x]) (⟨i, s.alice.keys.length, s.alice.masks.length⟩ :: s.alice.pend)
              (x :: u.alice.pend)
            refine ⟨getAt_left i _ _ _ hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · show getAt s.alice.masks.length (u.names ++ [Name.kid x false, Name.kid x true]) =
                some (Name.kid x false)
              rw [← L.lenA]
              exact getAt_two0 _ _ _
            · show getAt (s.alice.masks.length + 1)
                (u.names ++ [Name.kid x false, Name.kid x true]) = some (Name.kid x true)
              rw [← L.lenA]
              exact getAt_two1 _ _ _
            · show getAt s.alice.keys.length (u.chunks ++ [x]) = some x
              rw [← L.lenK]
              exact getAt_end _ _
            · exact look_len0 Slot.off _ _ _ _ (upd_length _ _ _).symm
            · exact look_len1 Slot.off _ _ _ _ (congrArg (· + 1) (upd_length _ _ _).symm)
            · exact look_snoc Hold.off _ _ _ rfl
            · refine pendL_mono _ _ _ _ _ _ _ _ (fun j y hj => getAt_left j _ _ _ hj)
                (fun n y hn => getAt_left n _ _ _ hn) ?_ ?_ _ _ L.pend
              · intro j y hj hw
                rw [gA j (getAt_lt j _ _ hj), hw]
                split <;> rfl
              · intro n y hn hw
                rw [look_append Hold.off n _ _ (by rw [← L.lenK]; exact getAt_lt n _ _ hn)]
                exact hw }
    · rw [ite_eq_right sp]
      have hs : step s (.attempt i acc) = s := by
        rw [step_attempt, ite_eq_right]
        intro e
        apply sp
        rw [L.maskA i x hx, e]
        rfl
      rw [hs]
      exact L

end Attempt

section Main

/-- One step: if the device memory matches the ledger of the game, then after any ledger
event, fed to the devices as their inputs, it matches it again. -/
theorem link_step (s : Sys) (u : World) (L : Link s u) (e : Ev) :
    Link (step s e) (wstep u e) := by
  cases e with
  | attempt i acc => exact link_attempt s u L i acc
  | confirm i ok => exact link_confirm s u L i ok
  | stray i => exact link_stray s u L i
  | restartA => exact link_restartA s u L
  | restartB => exact L

theorem link_run : ∀ (evs : List Ev) (s : Sys) (u : World), Link s u →
    Link (run s evs) (wrun u evs)
  | [], _, _, L => L
  | e :: es, s, u, L => link_run es (step s e) (wstep u e) (link_step s u L e)

/-- Devices that keep memory by names and see only their own inputs make the same decisions as
the ledger of the game by places. Starting from `p` shared spare masks and for any list of
events (attempts, answers, the adversary's own sendings, restarts) the link `Link` holds:
under each name from the dictionary Bob's memory shows the same state as the ledger under the
place of this name; Alice's memory shows the same with one correction: a place that waits for
an answer in the ledger is counted as empty by Alice, and she keeps the waiting as a list of
names of waiting attempts, and this list matches the list of the ledger. Under names outside
the dictionary there is nothing in the device memory. This concerns states, not values. -/
theorem devices_match_ledger (p : Nat) (evs : List Ev) :
    Link (run (init p) evs) (wrun (winit p) evs) :=
  link_run evs (init p) (winit p) (link_init p)

/-- Alice starts an attempt under the name `x` exactly when the ledger of the game permits an
attempt under the place of this name. -/
theorem same_start (s : Sys) (u : World) (L : Link s u) (i : Nat) (x : Name)
    (hx : getAt i u.names = some x) :
    u.alice.masks x = .spare ↔ look Slot.off i s.alice.masks = .spare := by
  rw [L.maskA i x hx]
  constructor
  · exact norm_spare _
  · intro e
    rw [e]
    rfl

/-- Bob has a spare mask under the name `x` exactly when the ledger of the game has it under
the place of this name. -/
theorem same_check (s : Sys) (u : World) (L : Link s u) (i : Nat) (x : Name)
    (hx : getAt i u.names = some x) :
    u.bob.masks x = .spare ↔ look Slot.off i s.bob.masks = .spare := by
  rw [L.maskB i x hx]

/-- The key under the name `x` is issued at Alice exactly when it is issued in the ledger of
the game under the place of this name. -/
theorem same_key (s : Sys) (u : World) (L : Link s u) (n : Nat) (x : Name)
    (hx : getAt n u.chunks = some x) :
    u.alice.keys x = .held ↔ look Hold.off n s.alice.keys = .held := by
  rw [L.keyA n x hx]
  cases look Hold.off n s.alice.keys
  · exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩

/-- Bob does not distinguish a rejected attempt of Alice from a rejected own sending of the
adversary under the same name: his memory after them is the same. Condition: the mask under this
name is spare at Alice's side, that is, the attempt did take place; otherwise there is no attempt at
all, and Bob's memory does not change. -/
theorem bob_blind (u : World) (i : Nat) (x : Name) (hx : getAt i u.names = some x)
    (sp : u.alice.masks x = .spare) :
    (wstep u (.attempt i false)).bob = (wstep u (.stray i)).bob := by
  rw [wstep_attempt, wstep_stray, hx]
  show (if u.alice.masks x = .spare then (⟨stepA u.alice (.start x),
    stepB u.bob (.recv x false), u.names ++ [.kid x false, .kid x true], u.chunks ++ [x]⟩ : World)
    else u).bob = stepB u.bob (.recv x false)
  rw [ite_eq_left sp]

/-- Two links together, for one state. If the device memory matches the ledger of the game
(`Link`), and the ledger matches the reserve of masks of the game (`Fidelity.FitS`), then
under the place of each name: Alice's spare mask is present in Alice's game, a used-up mask is
not present there, and Bob's mask is spare exactly when it is present in Bob's game. The
theorem says nothing about the values of the masks. Each of the two conditions is preserved
along the run (`link_step`; `Fidelity.fitS_attempt` and other transitions), but this is not
recorded as one theorem about the joint run. -/
theorem chain_masks {w : Nat} (s : Sys) (u : World) (mm : Memo) (pool : List (MCell w))
    (L : Link s u) (fit : FitS s mm pool) (i : Nat) (x : Name)
    (hx : getAt i u.names = some x) :
    (u.alice.masks x = .spare → (look (none, none) i pool).1 ≠ none) ∧
      (u.alice.masks x = .used → (look (none, none) i pool).1 = none) ∧
      (u.bob.masks x = .spare ↔ (look (none, none) i pool).2 ≠ none) := by
  refine ⟨fun h => fit.2.2.1 i ((same_start s u L i x hx).mp h), fun h => fit.2.2.2.1 i ?_,
    (same_check s u L i x hx).trans (fit.2.2.2.2.1 i)⟩
  rw [L.maskA i x hx] at h
  exact norm_used _ h

end Main

/-! ## One-time use by names -/

section Once

/-- The names that `f` gives on the inputs of a list, in order. -/
def collect {σ ι : Type} (stp : σ → ι → σ) (f : σ → ι → Option Name) : σ → List ι → List Name
  | _, [] => []
  | s, e :: es =>
    match f s e with
    | some x => x :: collect stp f (stp s e) es
    | none => collect stp f (stp s e) es

/-- How many times the name occurs in the list. -/
def occurs (x : Name) : List Name → Nat
  | [] => 0
  | y :: l => (if y = x then 1 else 0) + occurs x l

theorem collect_once {σ ι : Type} (stp : σ → ι → σ) (f : σ → ι → Option Name)
    (fin : σ → Name → Prop) (stays : ∀ s e x, fin s x → fin (stp s e) x)
    (fires : ∀ s e x, f s e = some x → ¬ fin s x ∧ fin (stp s e) x) :
    ∀ (ins : List ι) (s : σ) (x : Name), occurs x (collect stp f s ins) ≤ 1 := by
  have quiet : ∀ (ins : List ι) (s : σ) (x : Name), fin s x →
      occurs x (collect stp f s ins) = 0 := by
    intro ins
    induction ins with
    | nil =>
      intro s x _
      rfl
    | cons e es ih =>
      intro s x hf
      show occurs x (match f s e with
        | some y => y :: collect stp f (stp s e) es
        | none => collect stp f (stp s e) es) = 0
      cases hj : f s e with
      | none => exact ih _ x (stays s e x hf)
      | some y =>
        show (if y = x then 1 else 0) + occurs x (collect stp f (stp s e) es) = 0
        have ne : ¬ y = x := fun e' => (fires s e y hj).1 (e' ▸ hf)
        rw [ite_eq_right ne, ih _ x (stays s e x hf)]
  intro ins
  induction ins with
  | nil =>
    intro s x
    exact Nat.zero_le _
  | cons e es ih =>
    intro s x
    show occurs x (match f s e with
      | some y => y :: collect stp f (stp s e) es
      | none => collect stp f (stp s e) es) ≤ 1
    cases hj : f s e with
    | none => exact ih _ x
    | some y =>
      show (if y = x then 1 else 0) + occurs x (collect stp f (stp s e) es) ≤ 1
      by_cases e' : y = x
      · subst e'
        rw [ite_eq_left rfl, quiet es _ y (fires s e y hj).2]
        exact Nat.le_refl _
      · rw [ite_eq_right e', Nat.zero_add]
        exact ih _ x

/-- The name of the mask that Alice uses up on this input. -/
def useLA (a : LAlice) : AIn → Option Name
  | .start x => if a.masks x = .spare then some x else none
  | _ => none

/-- The name of the mask with which Bob checks the tag on this input. -/
def useLB (b : LBob) : BIn → Option Name
  | .recv x _ => if b.masks x = .spare then some x else none
  | _ => none

theorem fill_used (x : Slot) (h : x = .used) : fill x = .used := by
  subst h
  rfl

theorem stepA_used (a : LAlice) (e : AIn) (x : Name) (h : a.masks x = .used) :
    (stepA a e).masks x = .used := by
  cases e with
  | start y =>
    rw [stepA_start]
    by_cases sp : a.masks y = .spare
    · rw [ite_eq_left sp]
      show put a.masks y .used x = .used
      by_cases e : x = y
      · rw [e, put_same]
      · rw [put_other _ _ _ _ e]
        exact h
    · rw [ite_eq_right sp]
      exact h
  | answer y ok =>
    rw [stepA_answer]
    by_cases hh : has y a.pend = true
    · rw [ite_eq_left hh]
      cases ok with
      | false => exact h
      | true =>
        show put (put a.masks (.kid y false) (fill (a.masks (.kid y false)))) (.kid y true)
          (fill (a.masks (.kid y true))) x = .used
        by_cases e1 : x = .kid y true
        · rw [e1, put_same]
          exact fill_used _ (e1 ▸ h)
        · rw [put_other _ _ _ _ e1]
          by_cases e0 : x = .kid y false
          · rw [e0, put_same]
            exact fill_used _ (e0 ▸ h)
          · rw [put_other _ _ _ _ e0]
            exact h
    · rw [ite_eq_right hh]
      exact h
  | restart => exact h

theorem stepB_used (b : LBob) (e : BIn) (x : Name) (h : b.masks x = .used) :
    (stepB b e).masks x = .used := by
  cases e with
  | recv y ok =>
    rw [stepB_recv]
    by_cases sp : b.masks y = .spare
    · rw [ite_eq_left sp]
      have base : put b.masks y .used x = .used := by
        by_cases e : x = y
        · rw [e, put_same]
        · rw [put_other _ _ _ _ e]
          exact h
      cases ok with
      | false => exact base
      | true =>
        show put (put (put b.masks y .used) (.kid y false) (fill (b.masks (.kid y false))))
          (.kid y true) (fill (b.masks (.kid y true))) x = .used
        by_cases e1 : x = .kid y true
        · rw [e1, put_same]
          exact fill_used _ (e1 ▸ h)
        · rw [put_other _ _ _ _ e1]
          by_cases e0 : x = .kid y false
          · rw [e0, put_same]
            exact fill_used _ (e0 ▸ h)
          · rw [put_other _ _ _ _ e0]
            exact base
    · rw [ite_eq_right sp]
      exact h
  | restart => exact h

theorem kid_ne : ∀ (y : Name) (b : Bool), Name.kid y b ≠ y
  | .root _, _, e => nomatch e
  | .kid p c, _, e => kid_ne p c (Name.kid.inj e).1

theorem stepB_used_self (b : LBob) (y : Name) (ok : Bool) (sp : b.masks y = .spare) :
    (stepB b (.recv y ok)).masks y = .used := by
  rw [stepB_recv, ite_eq_left sp]
  cases ok with
  | false => exact put_same _ _ _
  | true =>
    show put (put (put b.masks y .used) (.kid y false) (fill (b.masks (.kid y false))))
      (.kid y true) (fill (b.masks (.kid y true))) y = .used
    rw [put_other _ _ _ _ (fun e => kid_ne y true e.symm),
      put_other _ _ _ _ (fun e => kid_ne y false e.symm), put_same]

/-- One-time use at Alice by names. For any initial memory and any inputs of hers — commands
to start an attempt, answers with any names and in any number, restarts — Alice uses up the
mask under each name at most once. -/
theorem alice_name_once (a : LAlice) (ins : List AIn) (x : Name) :
    occurs x (collect stepA useLA a ins) ≤ 1 :=
  collect_once stepA useLA (fun a x => a.masks x = .used) stepA_used (by
    intro a e x hu
    cases e with
    | start y =>
      have hu2 : (if a.masks y = .spare then some y else none) = some x := hu
      by_cases sp : a.masks y = .spare
      · rw [ite_eq_left sp] at hu2
        have e : y = x := Option.some.inj hu2
        subst e
        refine ⟨by rw [sp]; exact fun e => (nomatch e), ?_⟩
        rw [stepA_start, ite_eq_left sp]
        exact put_same _ _ _
      · rw [ite_eq_right sp] at hu2
        cases hu2
    | answer y ok => cases hu
    | restart => cases hu) ins a x

/-- One-time use at Bob by names. For any initial memory and any transmissions — from Alice or
from the adversary, accepted or rejected, in any order — Bob checks a tag with the mask under
each name at most once. -/
theorem bob_name_once (b : LBob) (ins : List BIn) (x : Name) :
    occurs x (collect stepB useLB b ins) ≤ 1 :=
  collect_once stepB useLB (fun b x => b.masks x = .used) stepB_used (by
    intro b e x hu
    cases e with
    | recv y ok =>
      have hu2 : (if b.masks y = .spare then some y else none) = some x := hu
      by_cases sp : b.masks y = .spare
      · rw [ite_eq_left sp] at hu2
        have e : y = x := Option.some.inj hu2
        subst e
        refine ⟨by rw [sp]; exact fun e => (nomatch e), ?_⟩
        exact stepB_used_self b y ok sp
      · rw [ite_eq_right sp] at hu2
        cases hu2
    | restart => cases hu) ins b x

end Once

/-! ## Two rejection cases from the review -/

section Cases

/-- The first case: Bob rejected Alice's attempt under the mask at place 0; then the attempt
under the remaining shared mask at place 1 is accepted, the answer arrived. -/
def caseA : List Ev := [.attempt 0 false, .attempt 1 true, .confirm 1 true]

/-- The second case: Bob rejected an adversary's own sending under the mask at place 0;
then the same. -/
def caseB : List Ev := [.stray 0, .attempt 1 true, .confirm 1 true]

/-- After the two cases Bob's memory is the same: it does not depend on who sent the rejected
transmission. -/
theorem cases_bob_same : (wrun (winit 2) caseA).bob = (wrun (winit 2) caseB).bob := rfl

/-- The names in the two cases. The places of the game differ: in the first case the reserve
has six places and the pieces two, and the key of the accepted attempt stands at place 1; in
the second case there are four places and one, and the key is at place 0. The names are the
same: in both cases both parties call the key of the accepted attempt `root 1`, and its new
masks `kid (root 1) false` and `kid (root 1) true`; both parties have the key and both masks
are spare. The mask `root 0` was used up by Bob in both cases. -/
theorem cases_named :
    (wrun (winit 2) caseA).names =
      [.root 0, .root 1, .kid (.root 0) false, .kid (.root 0) true, .kid (.root 1) false,
        .kid (.root 1) true] ∧
    (wrun (winit 2) caseB).names =
      [.root 0, .root 1, .kid (.root 1) false, .kid (.root 1) true] ∧
    (wrun (winit 2) caseA).chunks = [.root 0, .root 1] ∧
    (wrun (winit 2) caseB).chunks = [.root 1] ∧
    (wrun (winit 2) caseA).bob.keys (.root 1) = .held ∧
    (wrun (winit 2) caseA).bob.masks (.kid (.root 1) false) = .spare ∧
    (wrun (winit 2) caseA).bob.masks (.kid (.root 1) true) = .spare ∧
    (wrun (winit 2) caseA).bob.masks (.root 0) = .used ∧
    (wrun (winit 2) caseB).bob.keys (.root 1) = .held ∧
    (wrun (winit 2) caseB).bob.masks (.kid (.root 1) false) = .spare ∧
    (wrun (winit 2) caseB).bob.masks (.kid (.root 1) true) = .spare ∧
    (wrun (winit 2) caseB).bob.masks (.root 0) = .used ∧
    (wrun (winit 2) caseA).alice.keys (.root 1) = .held ∧
    (wrun (winit 2) caseA).alice.masks (.kid (.root 1) false) = .spare ∧
    (wrun (winit 2) caseA).alice.masks (.kid (.root 1) true) = .spare ∧
    (wrun (winit 2) caseB).alice.keys (.root 1) = .held ∧
    (wrun (winit 2) caseB).alice.masks (.kid (.root 1) false) = .spare ∧
    (wrun (winit 2) caseB).alice.masks (.kid (.root 1) true) = .spare := by
  decide

/-- The events of the run `caseRunA`: a rejected attempt under place 0, an attempt under place
1 with an answer, an attempt under place 4 with an answer. -/
def caseA' : List Ev :=
  [.attempt 0 false, .attempt 1 true, .confirm 1 true, .attempt 4 true, .confirm 4 true]

/-- The events of the run `caseRunB`: a rejected own sending under place 0, an attempt under
place 1 with an answer, an attempt under place 2 with an answer. -/
def caseB' : List Ev :=
  [.stray 0, .attempt 1 true, .confirm 1 true, .attempt 2 true, .confirm 2 true]

/-- The places used by the runs `caseRunA` and `caseRunB`, and their names. In the first case
the mask `kid (root 1) false` stands at place 4, and the keys of the attempts under `root 1`
and under `kid (root 1) false` at places 1 and 2. In the second case the same mask stands at
place 2, and the same keys at places 0 and 1. In both cases the third attempt took place:
Alice used up the mask `kid (root 1) false`, and both parties have a key under this name. -/
theorem cases_run_named :
    getAt 4 (wrun (winit 2) caseA').names = some (.kid (.root 1) false) ∧
    (wrun (winit 2) caseA').chunks = [.root 0, .root 1, .kid (.root 1) false] ∧
    getAt 2 (wrun (winit 2) caseB').names = some (.kid (.root 1) false) ∧
    (wrun (winit 2) caseB').chunks = [.root 1, .kid (.root 1) false] ∧
    (wrun (winit 2) caseA').alice.masks (.kid (.root 1) false) = .used ∧
    (wrun (winit 2) caseB').alice.masks (.kid (.root 1) false) = .used ∧
    (wrun (winit 2) caseA').alice.keys (.kid (.root 1) false) = .held ∧
    (wrun (winit 2) caseA').bob.keys (.kid (.root 1) false) = .held ∧
    (wrun (winit 2) caseB').alice.keys (.kid (.root 1) false) = .held ∧
    (wrun (winit 2) caseB').bob.keys (.kid (.root 1) false) = .held := by
  decide

end Cases

section CaseRuns

open WC (Tape tapes words mass tag)
open Counting
open KeyGrowth (View outOf padOf roundSize)
open KeyUse (Packet sealPacket verify)
open Confirm.Loss (Cell modifyAt)
open Retry.Data

variable {K : Type} {d v w c m : Nat}

/-- The verdict "something is wrong": there was a forgery, or the packet under the piece at
place `n1` or at place `n2` was not accepted. -/
def missedAt (n1 n2 : Nat) (s : State d v w c m) : Bool :=
  s.bad || !(taken n1 s.log && taken n2 s.log)

/-- An attempt with a corrupted tag under a shared mask in the game from `RetryData.lean`: Bob
rejects it and stays silent, nothing comes to Alice. If after it the count is zero for any
round key, it is zero together with it as well. -/
theorem lost_try_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool)
    (taps : Tape Bool (m+1)) (delta : BitVec w) (hd : delta ≠ 0) (i : Nat) {r : Nat}
    (s : State d v w c m)
    (next : View (((d + v) + c) + (w + w)) m w → Option (BitVec c) → Bool → Plan d v w c m r)
    (idle : Plan d v w c m r) (k : K) (pool rest : List (MCell w)) (x : BitVec w)
    (cell : modifyAt takeRound (none, none) i pool = ((some x, some x), rest))
    (zero : ∀ (vw : View (((d + v) + c) + (w + w)) m w)
      (key : BitVec (((d + v) + c) + (w + w))), vw.2.2 = false →
      realX hash (compile h dir V
        (s.grow dir i ⟨vw, none, false⟩ (chunkOf (outOf key)) (chunkOf (outOf key)))
        (next vw none false)) k (grown rest false false key key) = 0) :
    realX hash (compile h dir V s
      (.attempt i (tagShift taps delta) (fun _ rp => rp) next idle)) k pool = 0 := by
  show tryRound
      (afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
        realX hash (compile h dir V
          (s.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩ (chunkOf a)
            (chunkOf b))
          (next vw (replyOf vw b) (ackOf (fun _ rp => rp) vw a b))) k ps))
      (fun rest' => roundSize (((d + v) + c) + (w + w)) m *
        realX hash (compile h dir V s idle) k rest')
      hash (tagShift taps delta) k (modifyAt takeRound (none, none) i pool).1
      (modifyAt takeRound (none, none) i pool).2 = 0
  rw [cell]
  show mass (words (((d + v) + c) + (w + w))) (fun key =>
    mass (tapes (words (((d + v) + c) + (w + w))) m) (fun masks =>
      afterR (fun vw a b => ackOf (fun _ rp => rp) vw a b) (fun vw a b ps =>
        realX hash (compile h dir V
          (s.grow dir i ⟨vw, replyOf vw b, ackOf (fun _ rp => rp) vw a b⟩ (chunkOf a)
            (chunkOf b))
          (next vw (replyOf vw b) (ackOf (fun _ rp => rp) vw a b))) k ps) rest
        (tryView hash (tagShift taps delta) k x (some x) key masks) key
        (theirKey hash (tagShift taps delta) k x (some x) key masks))) = 0
  refine Eq.trans (mass_congr (g := fun _ => mass (tapes (words (((d + v) + c) + (w + w))) m)
    (fun _ => 0)) _ (fun key => mass_congr (g := fun _ => 0) _ (fun masks => ?_))) ?_
  · obtain ⟨acc, tk2⟩ := shift_try (d := d) (v := v) (c := c) hash taps delta k x key masks
    rw [tk2]
    have hv : (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
        masks).2.2 = false := by
      have e : (tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
          masks).2.2 = decide (delta = 0) := acc
      rw [e]
      exact decide_eq_false hd
    generalize tryView hash (tagShift (d := d) (v := v) (c := c) taps delta) k x (some x) key
      masks = tv at hv ⊢
    have hr : replyOf tv (outOf key) = none := by
      unfold replyOf
      rw [hv]
      rfl
    have hak : ackOf (fun _ rp => rp) tv (outOf key) (outOf key) = false := by
      unfold ackOf
      rw [hr]
      exact decide_eq_false (fun e => (nomatch e))
    show realX hash (compile h dir V
        (s.grow dir i ⟨tv, replyOf tv (outOf key),
          ackOf (fun _ rp => rp) tv (outOf key) (outOf key)⟩ (chunkOf (outOf key))
          (chunkOf (outOf key)))
        (next tv (replyOf tv (outOf key)) (ackOf (fun _ rp => rp) tv (outOf key) (outOf key))))
      k (grown rest (ackOf (fun _ rp => rp) tv (outOf key) (outOf key)) tv.2.2 key key) = 0
    rw [hak, hr, hv]
    exact zero tv key hv
  · rw [mass_const, mass_const, Nat.mul_zero, Nat.mul_zero]

/-- An adversary's own sending that Bob rejected: if after it the count is zero, it is
zero together with it as well. -/
theorem stray_zero (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (V : State d v w c m → Bool) (i : Nat)
    (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w) {r : Nat} (s : State d v w c m)
    (next : Plan d v w c m r) (k : K) (pool rest : List (MCell w)) (x : BitVec w)
    (cell : modifyAt takeSolo none i pool = (some x, rest))
    (rej : tag (hash k) x key ≠ tg)
    (zero : realX hash (compile h dir V s next) k rest = 0) :
    realX hash (compile h dir V s (.solo i key tg next)) k pool = 0 := by
  show realX hash (.solo i key tg (V ⟨s.cells, true, s.log⟩) (compile h dir V s next)) k pool = 0
  rw [realX_solo, cell]
  show (if tag (hash k) x key = tg then _
    else roundSize (((d + v) + c) + (w + w)) m * realX hash (compile h dir V s next) k rest) = 0
  rw [ite_eq_right rej, zero, Nat.mul_zero]

/-- Data under the shared pieces at places 1 and 2 without interference: both packets are
accepted, there is no forgery. -/
theorem data_zero12 (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (x y : BitVec d) (k : K)
    (pool : List (MCell w)) (s : State d v w c m) (u1 u2 : BitVec (d + v)) (first : Cell d v)
    (hc : s.cells = [first, ⟨some u1, some u1, none⟩, ⟨some u2, some u2, none⟩])
    (hb : s.bad = false) :
    realX hash (compile h dir (missedAt 1 2) s
      (.send 1 x (fun p1 => .deliver 1 p1 (fun _ =>
        .send 2 y (fun p2 => .deliver 2 p2 (fun _ => Plan.done (r := 0))))))) k pool = 0 := by
  obtain ⟨cells, bad, log⟩ := s
  have hc' : cells = [first, ⟨some u1, some u1, none⟩, ⟨some u2, some u2, none⟩] := hc
  have hb' : bad = false := hb
  subst hc'
  subst hb'
  have t1 : (sealPacket h u1 x).1 ^^^ outOf u1 = x := xor_cancel_right x (outOf u1)
  have t2 : (sealPacket h u2 y).1 ^^^ outOf u2 = y := xor_cancel_right y (outOf u2)
  show (if missedAt 1 2
      (⟨[first, ⟨none, none, some x⟩, ⟨none, none, some y⟩],
        (false || (verify h u1 (sealPacket h u1 x) &&
          decide ((sealPacket h u1 x).1 ^^^ outOf u1 ≠ x))) ||
          (verify h u2 (sealPacket h u2 y) &&
            decide ((sealPacket h u2 y).1 ^^^ outOf u2 ≠ y)),
        .inr (.checked 2 (sealPacket h u2 y) (verify h u2 (sealPacket h u2 y))) ::
          .inr (.sent 2 (sealPacket h u2 y)) ::
          .inr (.checked 1 (sealPacket h u1 x) (verify h u1 (sealPacket h u1 x))) ::
          .inr (.sent 1 (sealPacket h u1 x)) :: log⟩ : State d v w c m) = true
      then 1 else 0) * _ = 0
  rw [KeyUse.verify_seal, KeyUse.verify_seal, t1, t2]
  have e : missedAt 1 2
      (⟨[first, ⟨none, none, some x⟩, ⟨none, none, some y⟩],
        (false || (true && decide (x ≠ x))) || (true && decide (y ≠ y)),
        .inr (.checked 2 (sealPacket h u2 y) true) :: .inr (.sent 2 (sealPacket h u2 y)) ::
          .inr (.checked 1 (sealPacket h u1 x) true) :: .inr (.sent 1 (sealPacket h u1 x)) ::
          log⟩ : State d v w c m) = false := by
    simp [missedAt, taken]
  rw [e]
  exact Nat.zero_mul _

/-- Data under the shared pieces at places 0 and 1 without interference: both packets are
accepted, there is no forgery. -/
theorem data_zero01 (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (x y : BitVec d) (k : K)
    (pool : List (MCell w)) (s : State d v w c m) (u0 u1 : BitVec (d + v))
    (hc : s.cells = [⟨some u0, some u0, none⟩, ⟨some u1, some u1, none⟩])
    (hb : s.bad = false) :
    realX hash (compile h dir (missedAt 0 1) s
      (.send 0 x (fun p0 => .deliver 0 p0 (fun _ =>
        .send 1 y (fun p1 => .deliver 1 p1 (fun _ => Plan.done (r := 0))))))) k pool = 0 := by
  obtain ⟨cells, bad, log⟩ := s
  have hc' : cells = [⟨some u0, some u0, none⟩, ⟨some u1, some u1, none⟩] := hc
  have hb' : bad = false := hb
  subst hc'
  subst hb'
  have t0 : (sealPacket h u0 x).1 ^^^ outOf u0 = x := xor_cancel_right x (outOf u0)
  have t1 : (sealPacket h u1 y).1 ^^^ outOf u1 = y := xor_cancel_right y (outOf u1)
  show (if missedAt 0 1
      (⟨[⟨none, none, some x⟩, ⟨none, none, some y⟩],
        (false || (verify h u0 (sealPacket h u0 x) &&
          decide ((sealPacket h u0 x).1 ^^^ outOf u0 ≠ x))) ||
          (verify h u1 (sealPacket h u1 y) &&
            decide ((sealPacket h u1 y).1 ^^^ outOf u1 ≠ y)),
        .inr (.checked 1 (sealPacket h u1 y) (verify h u1 (sealPacket h u1 y))) ::
          .inr (.sent 1 (sealPacket h u1 y)) ::
          .inr (.checked 0 (sealPacket h u0 x) (verify h u0 (sealPacket h u0 x))) ::
          .inr (.sent 0 (sealPacket h u0 x)) :: log⟩ : State d v w c m) = true
      then 1 else 0) * _ = 0
  rw [KeyUse.verify_seal, KeyUse.verify_seal, t0, t1]
  have e : missedAt 0 1
      (⟨[⟨none, none, some x⟩, ⟨none, none, some y⟩],
        (false || (true && decide (x ≠ x))) || (true && decide (y ≠ y)),
        .inr (.checked 1 (sealPacket h u1 y) true) :: .inr (.sent 1 (sealPacket h u1 y)) ::
          .inr (.checked 0 (sealPacket h u0 x) true) :: .inr (.sent 0 (sealPacket h u0 x)) ::
          log⟩ : State d v w c m) = false := by
    simp [missedAt, taken]
  rw [e]
  exact Nat.zero_mul _

/-- The first case as a move of the game. Alice's attempt under the mask `root 0` reached Bob
with a corrupted tag (`delta ≠ 0`), and he rejected it. Then the attempt under the remaining
shared mask `root 1` is accepted, the answer arrived. Then the attempt under the mask
`kid (root 1) false` (in the game this is place 4) is accepted, the answer arrived. Under the
keys of these two attempts (in the game places 1 and 2) the messages `x` and `y` were sent,
and the packets arrived. The names of places are checked for the events of this move in
`cases_run_named`; that the move produces exactly these events can be seen from its
definition and is not stated as a separate theorem. -/
def caseRunA (taps : Tape Bool (m+1)) (delta : BitVec w) (x y : BitVec d) :
    APlan d v w c m 3 :=
  .attempt 0 (tagShift taps delta) (fun _ rp => rp) (fun _ _ =>
    .attempt 1 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
      .confirm 1 (fun _ =>
        .attempt 4 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
          .confirm 4 (fun _ =>
            .send 1 x (fun p1 => .deliver 1 p1 (fun _ =>
              .send 2 y (fun p2 => .deliver 2 p2 (fun _ => .done))))))
          .done)) .done) .done

/-- The second case as a move of the game. The adversary brought Bob an own sending under the
mask `root 0`. Then the same as in the first case: the attempt under `root 1` and the attempt
under `kid (root 1) false` (in the game this is place 2); the keys of these attempts stand in
the game at places 0 and 1. The names of places are checked for the events of this move in
`cases_run_named`. -/
def caseRunB (taps : Tape Bool (m+1)) (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w)
    (x y : BitVec d) : APlan d v w c m 3 :=
  .solo 0 key tg
    (.attempt 1 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
      .confirm 1 (fun _ =>
        .attempt 2 (tagShift taps 0) (fun _ rp => rp) (fun _ _ =>
          .confirm 2 (fun _ =>
            .send 0 x (fun p0 => .deliver 0 p0 (fun _ =>
              .send 1 y (fun p1 => .deliver 1 p1 (fun _ => .done))))))
          .done)) .done)

/-- After a rejected attempt of Alice the parties continue. For any hash keys, two shared
initial masks, any private randomness of Alice, any direction of the pieces and any nonzero
shift of the tag, there is no variant in which after the move `caseRunA` a forgery happened or
the packet under the key of the attempt `root 1` or under the key of the attempt
`kid (root 1) false` was not accepted. Both parties used both the key of the honest attempt
and its new mask. -/
theorem case_reject_attempt (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1)) (delta : BitVec w)
    (hd : delta ≠ 0) (x y : BitVec d) (k : K) (a0 a1 : BitVec w) :
    realX hash (compile h dir (missedAt 1 2) State.start
      (play dir 2 (caseRunA taps delta x y))) k
      [(some a0, some a0), (some a1, some a1)] = 0 := by
  refine lost_try_zero hash h dir _ taps delta hd 0 _ _ _ k _ _ a0 rfl ?_
  intro vw0 key0 hv0
  obtain ⟨o0, t0, b0⟩ := vw0
  have hb0 : b0 = false := hv0
  subst hb0
  refine honest_try_zero hash h dir _ taps 1 _ _ _ k _ _ a1 rfl ?_
  intro vw1 key1 hv1
  obtain ⟨o1, t1, b1⟩ := vw1
  have hb1 : b1 = true := hv1
  subst hb1
  refine honest_try_zero hash h dir _ taps 4 _ _ _ k _ _ (maskOne key1) rfl ?_
  intro vw2 key2 hv2
  obtain ⟨o2, t2, b2⟩ := vw2
  have hb2 : b2 = true := hv2
  subst hb2
  refine data_zero12 hash h dir x y k _ _ (chunkOf (outOf key1)) (chunkOf (outOf key2))
    (newChunk (dir 0) false false (chunkOf (outOf key0)) (chunkOf (outOf key0))) ?_ rfl
  show [newChunk (dir 0) false false (chunkOf (outOf key0)) (chunkOf (outOf key0)),
    newChunk (dir 1) true true (chunkOf (outOf key1)) (chunkOf (outOf key1)),
    newChunk (dir 4) true true (chunkOf (outOf key2)) (chunkOf (outOf key2))] = _
  rw [newChunk_both, newChunk_both (dir 4)]

/-- After a rejected own sending of the adversary the parties continue. For any hash key and
two shared initial masks for which Bob rejected the adversary's own sending (the tag did not
match), any private randomness of Alice and any direction of the pieces, there is no variant
in which after the move `caseRunB` a forgery happened or the packet under the key of the
attempt `root 1` or under the key of the attempt `kid (root 1) false` was not accepted. The
places of the game here differ from those in `case_reject_attempt`, while the names by which
the devices work are the same (`cases_named`). -/
theorem case_reject_stray (hash : K → BitVec (((d + v) + c) + (w + w)) → BitVec w)
    (h : BitVec d → BitVec v) (dir : Nat → Bool) (taps : Tape Bool (m+1))
    (key : BitVec (((d + v) + c) + (w + w))) (tg : BitVec w) (x y : BitVec d) (k : K)
    (a0 a1 : BitVec w) (rej : tag (hash k) a0 key ≠ tg) :
    realX hash (compile h dir (missedAt 0 1) State.start
      (play dir 2 (caseRunB taps key tg x y))) k
      [(some a0, some a0), (some a1, some a1)] = 0 := by
  refine stray_zero hash h dir _ 0 key tg _ _ k _ _ a0 rfl rej ?_
  refine honest_try_zero hash h dir _ taps 1 _ _ _ k _ _ a1 rfl ?_
  intro vw1 key1 hv1
  obtain ⟨o1, t1, b1⟩ := vw1
  have hb1 : b1 = true := hv1
  subst hb1
  refine honest_try_zero hash h dir _ taps 2 _ _ _ k _ _ (maskOne key1) rfl ?_
  intro vw2 key2 hv2
  obtain ⟨o2, t2, b2⟩ := vw2
  have hb2 : b2 = true := hv2
  subst hb2
  refine data_zero01 hash h dir x y k _ _ (chunkOf (outOf key1)) (chunkOf (outOf key2)) ?_ rfl
  show [newChunk (dir 1) true true (chunkOf (outOf key1)) (chunkOf (outOf key1)),
    newChunk (dir 2) true true (chunkOf (outOf key2)) (chunkOf (outOf key2))] = _
  rw [newChunk_both, newChunk_both (dir 2)]

end CaseRuns

/-! ## Refinements to the rules -/

section Clarify

theorem findP_dropP (i : Nat) : ∀ l : List Pend, findP i (dropP i l) = none
  | [] => rfl
  | e :: l => by
    show findP i (if e.mask = i then dropP i l else e :: dropP i l) = none
    by_cases em : e.mask = i
    · rw [ite_eq_left em]
      exact findP_dropP i l
    · rw [ite_eq_right em]
      show (if e.mask = i then some e else findP i (dropP i l)) = none
      rw [ite_eq_right em]
      exact findP_dropP i l

/-- Right after an answer with number `i` and a string that did not match, an answer with the
same number does not issue a key, even with the right string: the attempt no longer waits. An
answer with a number under which there was no waiting attempt does not change the state
(`Resume.stale_ignored`). -/
theorem mismatch_closes (s : Sys) (i : Nat) (ok : Bool) :
    issued (step s (.confirm i false)) (.confirm i ok) = none := by
  have hf : findP i (step s (.confirm i false)).alice.pend = none := by
    rw [step_confirm]
    cases h : findP i s.alice.pend with
    | none => exact h
    | some e => exact findP_dropP i s.alice.pend
  cases ok with
  | false => rfl
  | true =>
    show (match findP i (step s (.confirm i false)).alice.pend with
      | some e =>
        if look Hold.off e.chunk (step s (.confirm i false)).alice.keys = .wait then some e.chunk
        else none
      | none => none) = none
    rw [hf]

theorem findP_dropP_other (i j : Nat) : ∀ l : List Pend, findP i l = none →
    findP i (dropP j l) = none
  | [], _ => rfl
  | e :: l, h => by
    have h2 : (if e.mask = i then some e else findP i l) = none := h
    by_cases em : e.mask = i
    · rw [ite_eq_left em] at h2
      cases h2
    · rw [ite_eq_right em] at h2
      show findP i (if e.mask = j then dropP j l else e :: dropP j l) = none
      by_cases ej : e.mask = j
      · rw [ite_eq_left ej]
        exact findP_dropP_other i j l h2
      · rw [ite_eq_right ej]
        show (if e.mask = i then some e else findP i (dropP j l)) = none
        rw [ite_eq_right em]
        exact findP_dropP_other i j l h2

/-- If the mask under number `i` is used up at Alice's side and the attempt under it is not
waiting for an answer, it stays so after any event: there will be no new attempt under a used
up mask. -/
theorem closed_step (s : Sys) (i : Nat) (e : Ev) (hu : look Slot.off i s.alice.masks = .used)
    (hn : findP i s.alice.pend = none) : findP i (step s e).alice.pend = none := by
  cases e with
  | attempt j acc =>
    rw [step_attempt]
    by_cases sp : look Slot.off j s.alice.masks = .spare
    · rw [ite_eq_left sp]
      show (if j = i then some (⟨j, s.alice.keys.length, s.alice.masks.length⟩ : Pend)
        else findP i s.alice.pend) = none
      have ne : ¬ j = i := by
        intro e'
        rw [e', hu] at sp
        cases sp
      rw [ite_eq_right ne]
      exact hn
    · rw [ite_eq_right sp]
      exact hn
  | confirm j ok =>
    rw [step_confirm]
    cases hf : findP j s.alice.pend with
    | none => exact hn
    | some p => exact findP_dropP_other i j _ hn
  | stray j => exact hn
  | restartA => rfl
  | restartB => exact hn

theorem closed_run (i : Nat) : ∀ (evs : List Ev) (s : Sys),
    look Slot.off i s.alice.masks = .used → findP i s.alice.pend = none →
      findP i (run s evs).alice.pend = none
  | [], _, _, hn => hn
  | e :: es, s, hu, hn =>
    closed_run i es (step s e) (alice_used_stays s e i hu) (closed_step s i e hu hn)

/-- The first mismatch closes the waiting for good. If the mask under number `i` is already
used up at Alice's side (an attempt under it was made), then after an answer with this number
and a string that did not match, no answer with number `i` issues a key any more — neither at
once nor after any further events, even with the right string. The condition that the mask is
used up is essential: an answer with a number under which there was no attempt yet closes
nothing. -/
theorem mismatch_final (s : Sys) (i : Nat) (hu : look Slot.off i s.alice.masks = .used)
    (evs : List Ev) (ok : Bool) :
    issued (run (step s (.confirm i false)) evs) (.confirm i ok) = none := by
  have hf : findP i (step s (.confirm i false)).alice.pend = none := by
    rw [step_confirm]
    cases h : findP i s.alice.pend with
    | none => exact h
    | some e => exact findP_dropP i s.alice.pend
  have hr := closed_run i evs (step s (.confirm i false))
    (alice_used_stays s (.confirm i false) i hu) hf
  cases ok with
  | false => rfl
  | true =>
    show (match findP i (run (step s (.confirm i false)) evs).alice.pend with
      | some e =>
        if look Hold.off e.chunk (run (step s (.confirm i false)) evs).alice.keys = .wait
        then some e.chunk else none
      | none => none) = none
    rw [hr]

/-- The number of shared spare masks: places where the mask is spare at both Alice's and Bob's
side. Alice's reserve (the places where it is spare at her side) may be larger. -/
def common (s : Sys) : Nat :=
  ((List.range s.alice.masks.length).filter fun j =>
    decide (look Slot.off j s.alice.masks = .spare) &&
      decide (look Slot.off j s.bob.masks = .spare)).length

/-- The number of spare masks at Alice's side. -/
def aliceSpare (s : Sys) : Nat :=
  ((List.range s.alice.masks.length).filter fun j =>
    decide (look Slot.off j s.alice.masks = .spare)).length

/-- The issue of a key by Alice does not by itself replenish the shared reserve. Starting from
one shared mask:

* Bob rejected the attempt, and a matching string was later brought to Alice. Alice issues the
  key and sees two spare masks, Bob has neither: there was one shared mask, now there are
  zero.
* Bob accepted the attempt and the answer arrived: there are now two shared masks.
* Bob accepted the attempt, the answer did not arrive: zero shared masks until the answer
  comes. -/
theorem demo_one_sided :
    issued (step (init 1) (.attempt 0 false)) (.confirm 0 true) = some 0 ∧
    run (init 1) [.attempt 0 false, .confirm 0 true] =
      ⟨⟨[.used, .spare, .spare], [.held], []⟩, ⟨[.used, .off, .off], [.off]⟩, [0]⟩ ∧
    common (init 1) = 1 ∧
    common (run (init 1) [.attempt 0 false, .confirm 0 true]) = 0 ∧
    aliceSpare (run (init 1) [.attempt 0 false, .confirm 0 true]) = 2 ∧
    common (run (init 1) [.attempt 0 true, .confirm 0 true]) = 2 ∧
    common (run (init 1) [.attempt 0 true]) = 0 := by
  decide

end Clarify


end Devices
end Retry
