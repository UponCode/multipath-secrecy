import Multipath

set_option autoImplicit false

/-!
# Loss of key packets: the threshold "any `k` of `n`" (T4)

In `Multipath.lean` the key is split into `m + 1` packets and is reassembled only from all
packets: the loss of one packet deprives Bob of the key. Here the key is reassembled from any `k`
packets out of `n`, while any `k − 1` packets say nothing about it.

Method. The key is split into parts by XOR masks, as in `Multipath.lean`, but there are as many
parts as there are sets of `k − 1` channels. The part corresponding to a set is carried by all
channels outside that set. The packet of a channel consists of all the parts it carries. Any `k`
channels do not fit into any set of `k − 1`, hence together they carry all the parts. Any `k − 1`
channels lie in some set and do not see the part corresponding to it. In the theorems the
threshold is written as `j + 1`, where `j = k − 1`.

* `recover_shares`, `blind_perfect_secrecy` — reassembly and secrecy for any distribution of
  parts over channels.
* `threshold_recover`, `threshold_secrecy` — T4: threshold `j + 1` of `n` for any `j ≤ n`.
* `threshold_tight` — the bound: the packets of `j + 1` channels determine the key.
* `threshold_accounting` — cost: the number of parts and how many channels carry each.
* `viewCount_eq` — reduction to `Multipath.partial_view_perfect_secrecy`.
* `demoThreshold` — an example: any two channels out of three.

What is assumed and where it is recorded:
* A2, private randomness. The masks are uniform and independent of each other and of the key:
  the count in `viewCount` runs over the list `tapes (words L) m`, in which each tuple occurs
  once.
* A1 as a threshold. The adversary sees the packets of at most `j` channels out of `n`; the
  condition of the secrecy theorem is `tapped s ≤ j`. The set `s` is fixed in advance and does
  not depend on the packets.
* The adversary is passive: it reads packets and changes nothing. The loss of a packet is an
  erasure: the receiver knows which channels delivered, and the delivered packets are
  unmodified.
* One round, as in `Multipath.lean`.

Cost. The packet of a channel is longer than the key: a channel carries one part for each set of
`j` channels that it does not belong to. Schemes with a packet as long as the key require
finite-field arithmetic; the project has none.

What is not here. An adversary that modifies packets: the tag check and Bob's response
from `AuthenticatedRound.lean` are not carried over to the threshold distribution. Several
rounds.
-/

namespace Threshold

open WC (Tape tapes words)
open Multipath (split combine observe tapped maskCount combine_split
  partial_view_perfect_secrecy)

/-! ## Sets of channels -/

section Sets

/-- A tape as a list. -/
def toList {T : Type} : {n : Nat} → Tape T n → List T
  | _, .nil => []
  | _, .cons x xs => x :: toList xs

/-- A list as a tape. -/
def ofList {T : Type} : (l : List T) → Tape T l.length
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

theorem toList_ofList {T : Type} : ∀ (l : List T), toList (ofList l) = l
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (toList_ofList xs)

theorem toList_length {T : Type} : ∀ {n : Nat} (t : Tape T n), (toList t).length = n
  | _, .nil => rfl
  | _, .cons _ xs => congrArg (· + 1) (toList_length xs)

/-- At least one common channel is marked in both sets. -/
def meets : {n : Nat} → Tape Bool n → Tape Bool n → Bool
  | _, .nil, .nil => false
  | _, .cons a as, .cons b bs => (a && b) || meets as bs

/-- Every channel marked in the first set is also marked in the second. -/
def inside : {n : Nat} → Tape Bool n → Tape Bool n → Bool
  | _, .nil, .nil => true
  | _, .cons a as, .cons b bs => (!a || b) && inside as bs

/-- The complement of a set of channels. -/
def flip : {n : Nat} → Tape Bool n → Tape Bool n
  | _, .nil => .nil
  | _, .cons a as => .cons (!a) (flip as)

theorem meets_flip : ∀ {n : Nat} (s c : Tape Bool n), meets s (flip c) = !inside s c
  | _, .nil, .nil => rfl
  | _, .cons a as, .cons b bs => by
    show ((a && !b) || meets as (flip bs)) = !((!a || b) && inside as bs)
    rw [meets_flip as bs]
    cases a <;> cases b <;> cases inside as bs <;> rfl

theorem tapped_inside : ∀ {n : Nat} (s c : Tape Bool n), inside s c = true →
    tapped s ≤ tapped c
  | _, .nil, .nil, _ => Nat.le_refl 0
  | _, .cons a as, .cons b bs, h => by
    have hh : ((!a || b) && inside as bs) = true := h
    have tail : inside as bs = true := by
      cases hi : inside as bs with
      | true => rfl
      | false => rw [hi, Bool.and_false] at hh; exact absurd hh (by simp)
    have ih := tapped_inside as bs tail
    show (if a = true then 1 else 0) + tapped as ≤ (if b = true then 1 else 0) + tapped bs
    cases a <;> cases b
    · show 0 + tapped as ≤ 0 + tapped bs
      omega
    · show 0 + tapped as ≤ 1 + tapped bs
      omega
    · rw [tail] at hh
      exact absurd hh (by simp)
    · show 1 + tapped as ≤ 1 + tapped bs
      omega

theorem tapped_flip : ∀ {n : Nat} (c : Tape Bool n), tapped (flip c) + tapped c = n
  | _, .nil => rfl
  | _, .cons a as => by
    have ih := tapped_flip as
    show (if (!a) = true then 1 else 0) + tapped (flip as) +
      ((if a = true then 1 else 0) + tapped as) = _
    cases a
    · show 1 + tapped (flip as) + (0 + tapped as) = _
      omega
    · show 0 + tapped (flip as) + (1 + tapped as) = _
      omega

end Sets

/-! ## Distribution of key parts over channels -/

section Shares

variable {L n : Nat}

/-- What an observer of the channels `s` sees of one key part carried by the channels `row`: its
copy in every channel that it sees and that carries this part. -/
def rowView : {n : Nat} → Tape Bool n → Tape Bool n → BitVec L → Tape (Option (BitVec L)) n
  | _, .nil, .nil, _ => .nil
  | _, .cons a as, .cons b bs, p => .cons (if a && b then some p else none) (rowView as bs p)

/-- The channel packets as seen by an observer of the set `s`. The key is split into parts; the
part with index `j` is carried by the channels `rows[j]`. The record is by parts: for each part
its copies in the channels that the observer sees are listed. The packet of a channel is a
column of this record: all the parts that the channel carries. The observer knows the position in
the record: it knows which channel carries which part. -/
def shareView (s : Tape Bool n) : {k : Nat} → Tape (Tape Bool n) k → Tape (BitVec L) k →
    Tape (Tape (Option (BitVec L)) n) k
  | _, .nil, .nil => .nil
  | _, .cons row rows, .cons p ps => .cons (rowView s row p) (shareView s rows ps)

/-- Which key parts are visible to an observer of the set `s`: a part is visible if at least one
channel that the observer sees carries it. -/
def seenTaps (s : Tape Bool n) : {k : Nat} → Tape (Tape Bool n) k → Tape Bool k
  | _, .nil => .nil
  | _, .cons row rows => .cons (meets s row) (seenTaps s rows)

/-- The first copy of a part among those seen. -/
def rowMerge : {n : Nat} → Tape (Option (BitVec L)) n → Option (BitVec L)
  | _, .nil => none
  | _, .cons v vs =>
    match v with
    | some p => some p
    | none => rowMerge vs

/-- The parts seen, without repeats: one copy of each. -/
def mergeAll : {k : Nat} → Tape (Tape (Option (BitVec L)) n) k → Tape (Option (BitVec L)) k
  | _, .nil => .nil
  | _, .cons v vs => .cons (rowMerge v) (mergeAll vs)

/-- The copies of a part in the channels that the observer sees, given the value of the part. -/
def rowSpread : {n : Nat} → Tape Bool n → Tape Bool n → Option (BitVec L) →
    Tape (Option (BitVec L)) n
  | _, .nil, .nil, _ => .nil
  | _, .cons a as, .cons b bs, o => .cons (if a && b then o else none) (rowSpread as bs o)

/-- The record by parts, reconstructed from the parts without repeats. -/
def spreadAll (s : Tape Bool n) : {k : Nat} → Tape (Tape Bool n) k →
    Tape (Option (BitVec L)) k → Tape (Tape (Option (BitVec L)) n) k
  | _, .nil, .nil => .nil
  | _, .cons row rows, .cons o os => .cons (rowSpread s row o) (spreadAll s rows os)

theorem rowMerge_view : ∀ {n : Nat} (s row : Tape Bool n) (p : BitVec L),
    rowMerge (rowView s row p) = if meets s row = true then some p else none
  | _, .nil, .nil, _ => rfl
  | _, .cons a as, .cons b bs, p => by
    have ih := rowMerge_view as bs p
    cases hab : (a && b) with
    | true =>
      show rowMerge (.cons (if (a && b) = true then some p else none) (rowView as bs p)) =
        if ((a && b) || meets as bs) = true then some p else none
      rw [hab]
      rfl
    | false =>
      show rowMerge (.cons (if (a && b) = true then some p else none) (rowView as bs p)) =
        if ((a && b) || meets as bs) = true then some p else none
      rw [hab, Bool.false_or]
      exact ih

theorem rowSpread_some : ∀ {n : Nat} (s row : Tape Bool n) (p : BitVec L),
    rowSpread s row (some p) = rowView s row p
  | _, .nil, .nil, _ => rfl
  | _, .cons _ as, .cons _ bs, p => congrArg _ (rowSpread_some as bs p)

theorem rowSpread_none : ∀ {n : Nat} (s row : Tape Bool n) (p : BitVec L),
    meets s row = false → rowSpread s row (none : Option (BitVec L)) = rowView s row p
  | _, .nil, .nil, _, _ => rfl
  | _, .cons a as, .cons b bs, p, h => by
    have hh : ((a && b) || meets as bs) = false := h
    have hab : (a && b) = false := by
      cases e : (a && b) with
      | false => rfl
      | true => rw [e] at hh; exact absurd hh (by simp)
    have tail : meets as bs = false := by
      rw [hab, Bool.false_or] at hh
      exact hh
    show Tape.cons (if (a && b) = true then none else none) (rowSpread as bs none) =
      Tape.cons (if (a && b) = true then some p else none) (rowView as bs p)
    rw [hab, rowSpread_none as bs p tail]
    rfl

theorem rowView_spread {n : Nat} (s row : Tape Bool n) (p : BitVec L) :
    rowView s row p = rowSpread s row (if meets s row = true then some p else none) := by
  cases h : meets s row with
  | true => exact (rowSpread_some s row p).symm
  | false => exact (rowSpread_none s row p h).symm

/-- The record by parts is determined by which parts are visible and by their values. -/
theorem shareView_spread (s : Tape Bool n) : ∀ {k : Nat} (rows : Tape (Tape Bool n) k)
    (ps : Tape (BitVec L) k),
    shareView s rows ps = spreadAll s rows (observe (seenTaps s rows) ps)
  | _, .nil, .nil => rfl
  | _, .cons row rows, .cons p ps => by
    show Tape.cons (rowView s row p) (shareView s rows ps) =
      Tape.cons (rowSpread s row (if meets s row = true then some p else none))
        (spreadAll s rows (observe (seenTaps s rows) ps))
    rw [← rowView_spread, shareView_spread s rows ps]

/-- From the record by parts the visible parts are recovered uniquely. -/
theorem mergeAll_view (s : Tape Bool n) : ∀ {k : Nat} (rows : Tape (Tape Bool n) k)
    (ps : Tape (BitVec L) k),
    mergeAll (shareView s rows ps) = observe (seenTaps s rows) ps
  | _, .nil, .nil => rfl
  | _, .cons row rows, .cons p ps => by
    show Tape.cons (rowMerge (rowView s row p)) (mergeAll (shareView s rows ps)) =
      Tape.cons (if meets s row = true then some p else none) (observe (seenTaps s rows) ps)
    rw [rowMerge_view, mergeAll_view s rows ps]

/-- The number of mask tuples for which an observer of the channels `s` sees exactly `view` if
the key equals `key`. All tuples of `m` masks of `L` bits are enumerated, each once. -/
def viewCount {m : Nat} (rows : Tape (Tape Bool n) (m+1)) (s : Tape Bool n) (key : BitVec L)
    (view : Tape (Tape (Option (BitVec L)) n) (m+1)) : Nat :=
  (tapes (words L) m).countP (fun masks => decide (shareView s rows (split key masks) = view))

/-- The count of observations by channels reduces to the count of observations by parts from
`Multipath.lean`. -/
theorem viewCount_eq {m : Nat} (rows : Tape (Tape Bool n) (m+1)) (s : Tape Bool n)
    (key : BitVec L) (view : Tape (Tape (Option (BitVec L)) n) (m+1)) :
    viewCount rows s key view =
      if spreadAll s rows (mergeAll view) = view then
        maskCount (seenTaps s rows) key (mergeAll view)
      else 0 := by
  unfold viewCount maskCount
  by_cases hc : spreadAll s rows (mergeAll view) = view
  · rw [ite_eq_left hc]
    apply List.countP_congr
    intro masks _
    constructor
    · intro h
      have e := of_decide_eq_true h
      apply decide_eq_true
      rw [← e]
      exact (mergeAll_view s rows (split key masks)).symm
    · intro h
      have e := of_decide_eq_true h
      apply decide_eq_true
      rw [shareView_spread, e]
      exact hc
  · rw [ite_eq_right hc]
    apply List.countP_eq_zero.mpr
    intro masks _ h
    have e := of_decide_eq_true h
    apply hc
    rw [← e, mergeAll_view, ← shareView_spread]

end Shares

/-! ## Secrecy and reassembly for an arbitrary distribution -/

section General

variable {L n : Nat}

theorem seen_le (s : Tape Bool n) : ∀ {k : Nat} (rows : Tape (Tape Bool n) k),
    tapped (seenTaps s rows) ≤ k
  | _, .nil => Nat.le_refl 0
  | _, .cons row rows => by
    have ih := seen_le s rows
    show (if meets s row = true then 1 else 0) + tapped (seenTaps s rows) ≤ _
    cases meets s row
    · show 0 + tapped (seenTaps s rows) ≤ _
      omega
    · show 1 + tapped (seenTaps s rows) ≤ _
      omega

/-- If the observer does not see at least one part, fewer parts are visible than there are in
total. -/
theorem seen_lt (s : Tape Bool n) : ∀ {k : Nat} (rows : Tape (Tape Bool n) k),
    (∃ row ∈ toList rows, meets s row = false) → tapped (seenTaps s rows) + 1 ≤ k
  | _, .nil, h => by
    obtain ⟨_, hr, _⟩ := h
    cases hr
  | _, .cons row rows, h => by
    obtain ⟨r, hr, hm⟩ := h
    have le := seen_le s rows
    show (if meets s row = true then 1 else 0) + tapped (seenTaps s rows) + 1 ≤ _
    cases List.mem_cons.mp hr with
    | inl e =>
      rw [← e, hm]
      show 0 + tapped (seenTaps s rows) + 1 ≤ _
      omega
    | inr tail =>
      have ih := seen_lt s rows ⟨r, tail, hm⟩
      cases meets s row
      · show 0 + tapped (seenTaps s rows) + 1 ≤ _
        omega
      · show 1 + tapped (seenTaps s rows) + 1 ≤ _
        omega

/-- Secrecy for an arbitrary distribution of parts over channels, in counting form. The adversary
is passive and computationally unbounded; it sees the packets of the channels of the set `s`. If
at least one key part is carried by none of these channels, then for any two keys and any
observation the number of mask tuples giving this observation is the same. The set `s` is fixed
in advance and does not depend on the packets. -/
theorem blind_perfect_secrecy {m : Nat} (rows : Tape (Tape Bool n) (m+1)) (s : Tape Bool n)
    (blind : ∃ row ∈ toList rows, meets s row = false) (key key' : BitVec L)
    (view : Tape (Tape (Option (BitVec L)) n) (m+1)) :
    viewCount rows s key view = viewCount rows s key' view := by
  rw [viewCount_eq, viewCount_eq,
    partial_view_perfect_secrecy (seenTaps s rows)
      (Nat.le_of_succ_le_succ (seen_lt s rows blind)) key key']

/-- All the parts, if each is visible. -/
def collect : {k : Nat} → Tape (Option (BitVec L)) k → Option (Tape (BitVec L) k)
  | _, .nil => some .nil
  | _, .cons v vs =>
    match v, collect vs with
    | some p, some ps => some (.cons p ps)
    | _, _ => none

/-- Reassembly of the key from the delivered packets. The receiver takes one copy of each part and
adds them up. If some part is in none of the delivered packets, the key is not reassembled. The
receiver knows which channels delivered: a lost packet is visible as absent. -/
def recover {k : Nat} (view : Tape (Tape (Option (BitVec L)) n) k) : Option (BitVec L) :=
  (collect (mergeAll view)).map combine

theorem collect_seen (s : Tape Bool n) : ∀ {k : Nat} (rows : Tape (Tape Bool n) k)
    (ps : Tape (BitVec L) k), (∀ row ∈ toList rows, meets s row = true) →
      collect (observe (seenTaps s rows) ps) = some ps
  | _, .nil, .nil, _ => rfl
  | _, .cons row rows, .cons p ps, h => by
    have h0 : meets s row = true := h row List.mem_cons_self
    have ih := collect_seen s rows ps (fun r hr => h r (List.mem_cons_of_mem _ hr))
    show collect (.cons (if meets s row = true then some p else none)
      (observe (seenTaps s rows) ps)) = _
    rw [ite_eq_left h0]
    show (match some p, collect (observe (seenTaps s rows) ps) with
      | some p, some ps => some (Tape.cons p ps)
      | _, _ => none) = _
    rw [ih]

/-- Reassembly for an arbitrary distribution. If every part of the key is carried by at least one
delivered channel, the receiver reassembles Alice's key for any masks. The other channels may be
lost. -/
theorem recover_shares {m : Nat} (rows : Tape (Tape Bool n) (m+1)) (s : Tape Bool n)
    (all : ∀ row ∈ toList rows, meets s row = true) (key : BitVec L)
    (masks : Tape (BitVec L) m) :
    recover (shareView s rows (split key masks)) = some key := by
  unfold recover
  rw [mergeAll_view, collect_seen s rows _ all]
  show some (combine (split key masks)) = some key
  rw [combine_split]

end General

/-! ## The threshold: any `j + 1` channels out of `n` -/

section Threshold

/-- All sets of `n` channels in which exactly `j` are marked. -/
def subsets : (n j : Nat) → List (Tape Bool n)
  | 0, 0 => [.nil]
  | 0, _+1 => []
  | n+1, 0 => (subsets n 0).map (.cons false)
  | n+1, j+1 => (subsets n j).map (.cons true) ++ (subsets n (j+1)).map (.cons false)

theorem subsets_tapped : ∀ (n j : Nat) (c : Tape Bool n), c ∈ subsets n j → tapped c = j
  | 0, 0, c, h => by
    have e : c = .nil := List.mem_singleton.mp h
    rw [e]
    rfl
  | 0, _+1, _, h => by cases h
  | n+1, 0, c, h => by
    obtain ⟨c', hc', e⟩ := List.mem_map.mp h
    rw [← e]
    show 0 + tapped c' = 0
    rw [subsets_tapped n 0 c' hc']
  | n+1, j+1, c, h => by
    cases List.mem_append.mp h with
    | inl h1 =>
      obtain ⟨c', hc', e⟩ := List.mem_map.mp h1
      rw [← e]
      show 1 + tapped c' = j + 1
      rw [subsets_tapped n j c' hc', Nat.add_comm]
    | inr h2 =>
      obtain ⟨c', hc', e⟩ := List.mem_map.mp h2
      rw [← e]
      show 0 + tapped c' = j + 1
      rw [subsets_tapped n (j+1) c' hc', Nat.zero_add]

theorem tapped_le_len : ∀ {n : Nat} (t : Tape Bool n), tapped t ≤ n
  | _, .nil => Nat.le_refl 0
  | _, .cons a as => by
    have ih := tapped_le_len as
    show (if a = true then 1 else 0) + tapped as ≤ _
    cases a
    · show 0 + tapped as ≤ _
      omega
    · show 1 + tapped as ≤ _
      omega

/-- Any set of at most `j` channels lies in some set of exactly `j` channels. -/
theorem subsets_cover : ∀ (n j : Nat) (t : Tape Bool n), tapped t ≤ j → j ≤ n →
    ∃ c ∈ subsets n j, inside t c = true
  | 0, 0, .nil, _, _ => ⟨.nil, List.mem_singleton.mpr rfl, rfl⟩
  | 0, _+1, _, _, h => absurd h (by omega)
  | n+1, 0, .cons a as, ht, _ => by
    cases a with
    | true =>
      have bad : 1 + tapped as ≤ 0 := ht
      exact absurd bad (by omega)
    | false =>
      have ht' : tapped as ≤ 0 := by
        have t0 : 0 + tapped as ≤ 0 := ht
        omega
      obtain ⟨c, hc, hin⟩ := subsets_cover n 0 as ht' (Nat.zero_le n)
      refine ⟨.cons false c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      show ((!false || false) && inside as c) = true
      rw [hin]
      rfl
  | n+1, j+1, .cons a as, ht, hj => by
    cases a with
    | true =>
      have ht' : tapped as ≤ j := by
        have t1 : 1 + tapped as ≤ j + 1 := ht
        omega
      obtain ⟨c, hc, hin⟩ := subsets_cover n j as ht' (by omega)
      refine ⟨.cons true c,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)), ?_⟩
      show ((!true || true) && inside as c) = true
      rw [hin]
      rfl
    | false =>
      by_cases hle : j + 1 ≤ n
      · have ht0 : tapped as ≤ j + 1 := by
          have t0 : 0 + tapped as ≤ j + 1 := ht
          omega
        obtain ⟨c, hc, hin⟩ := subsets_cover n (j+1) as ht0 hle
        refine ⟨.cons false c,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)), ?_⟩
        show ((!false || false) && inside as c) = true
        rw [hin]
        rfl
      · have ht' : tapped as ≤ j := by
          have len := tapped_le_len as
          omega
        obtain ⟨c, hc, hin⟩ := subsets_cover n j as ht' (by omega)
        refine ⟨.cons true c,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)), ?_⟩
        show ((!false || true) && inside as c) = true
        rw [hin]
        rfl

/-- A distribution of key parts over channels: the number of parts and the set of channels
carrying each part. There are `m + 1` parts and `m` masks. -/
structure Scheme (n : Nat) where
  m : Nat
  rows : Tape (Tape Bool n) (m+1)

/-- A distribution from a nonempty list of rows. -/
def Scheme.ofList {n : Nat} : (l : List (Tape Bool n)) → l ≠ [] → Scheme n
  | [], h => absurd rfl h
  | row :: rest, _ => ⟨rest.length, .cons row (Threshold.ofList rest)⟩

theorem Scheme.ofList_rows {n : Nat} : ∀ (l : List (Tape Bool n)) (h : l ≠ []),
    toList (Scheme.ofList l h).rows = l
  | [], h => absurd rfl h
  | row :: rest, _ => congrArg (row :: ·) (toList_ofList rest)

/-- The set in which no channel is marked. -/
def noChannels : (n : Nat) → Tape Bool n
  | 0 => .nil
  | n+1 => .cons false (noChannels n)

theorem tapped_noChannels : ∀ (n : Nat), tapped (noChannels n) = 0
  | 0 => rfl
  | n+1 => by
    show 0 + tapped (noChannels n) = 0
    rw [tapped_noChannels n]

/-- The rows of the threshold distribution: for each set of `j` channels there is one key part,
carried by all channels outside that set. -/
def thresholdRows (n j : Nat) : List (Tape Bool n) := (subsets n j).map flip

theorem thresholdRows_ne (n j : Nat) (h : j ≤ n) : thresholdRows n j ≠ [] := by
  obtain ⟨c, hc, _⟩ := subsets_cover n j (noChannels n)
    (by rw [tapped_noChannels]; exact Nat.zero_le j) h
  intro e
  have mem : flip c ∈ thresholdRows n j := List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [e] at mem
  cases mem

/-- The threshold distribution: the key is reassembled from any `j + 1` channels out of `n`. -/
def threshold (n j : Nat) (h : j ≤ n) : Scheme n :=
  Scheme.ofList (thresholdRows n j) (thresholdRows_ne n j h)

theorem threshold_rows (n j : Nat) (h : j ≤ n) :
    toList (threshold n j h).rows = thresholdRows n j :=
  Scheme.ofList_rows _ _

/-- T4, reassembly. There are `n` channels, the threshold is `j + 1`. If the packets of at least
`j + 1` channels arrived, whichever they are, the receiver reassembles Alice's key for any masks.
The other packets may be lost; the receiver knows which arrived. The delivered packets are
unmodified. -/
theorem threshold_recover {L : Nat} (n j : Nat) (h : j ≤ n) (s : Tape Bool n)
    (enough : j + 1 ≤ tapped s) (key : BitVec L)
    (masks : Tape (BitVec L) (threshold n j h).m) :
    recover (shareView s (threshold n j h).rows (split key masks)) = some key := by
  apply recover_shares
  intro row hrow
  rw [threshold_rows] at hrow
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hrow
  rw [← e, meets_flip]
  cases hin : inside s c with
  | false => rfl
  | true =>
    have le := tapped_inside s c hin
    rw [subsets_tapped n j c hc] at le
    exact absurd le (by omega)

/-- T4, perfect secrecy in counting form. There are `n` channels, the threshold is `j + 1`. The
adversary is passive, computationally unbounded, and sees the packets of at most `j` channels;
which ones is arbitrary, but the set is fixed in advance. Then for any two keys and any
observation the number of mask tuples giving this observation is the same: the observation does
not change the distribution of the key. -/
theorem threshold_secrecy {L : Nat} (n j : Nat) (h : j ≤ n) (s : Tape Bool n)
    (few : tapped s ≤ j) (key key' : BitVec L)
    (view : Tape (Tape (Option (BitVec L)) n) ((threshold n j h).m + 1)) :
    viewCount (threshold n j h).rows s key view =
      viewCount (threshold n j h).rows s key' view := by
  apply blind_perfect_secrecy
  obtain ⟨c, hc, hin⟩ := subsets_cover n j s few h
  refine ⟨flip c, ?_, ?_⟩
  · rw [threshold_rows]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · rw [meets_flip, hin]
    rfl

/-- The bound: the threshold is tight. The packets of any `j + 1` channels determine the key: two
different keys never give the same observation under any masks. The condition `tapped s ≤ j` in
`threshold_secrecy` cannot be dropped. -/
theorem threshold_tight {L : Nat} (n j : Nat) (h : j ≤ n) (s : Tape Bool n)
    (enough : j + 1 ≤ tapped s) (key key' : BitVec L)
    (masks masks' : Tape (BitVec L) (threshold n j h).m)
    (same : shareView s (threshold n j h).rows (split key masks) =
      shareView s (threshold n j h).rows (split key' masks')) : key = key' := by
  have a := threshold_recover n j h s enough key masks
  have b := threshold_recover n j h s enough key' masks'
  rw [same] at a
  exact Option.some.inj (a.symm.trans b)

/-- The binomial coefficient. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

theorem subsets_length : ∀ (n j : Nat), (subsets n j).length = choose n j
  | 0, 0 => rfl
  | 0, _+1 => rfl
  | n+1, 0 => by
    show ((subsets n 0).map _).length = 1
    rw [List.length_map, subsets_length n 0]
    cases n <;> rfl
  | n+1, j+1 => by
    show ((subsets n j).map _ ++ (subsets n (j+1)).map _).length =
      choose n j + choose n (j+1)
    rw [List.length_append, List.length_map, List.length_map, subsets_length n j,
      subsets_length n (j+1)]

/-- Cost accounting of the threshold distribution. There are as many key parts as there are sets
of `j` channels: the binomial coefficient of `n` and `j`. Each part is carried by exactly `n − j`
channels. There is one mask fewer than parts; each part and each mask has the length of the
key. -/
theorem threshold_accounting (n j : Nat) (h : j ≤ n) :
    (threshold n j h).m + 1 = choose n j ∧
    ∀ row ∈ toList (threshold n j h).rows, tapped row + j = n := by
  constructor
  · rw [← toList_length (threshold n j h).rows, threshold_rows]
    show ((subsets n j).map flip).length = _
    rw [List.length_map, subsets_length]
  · intro row hrow
    rw [threshold_rows] at hrow
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hrow
    rw [← e]
    have t := tapped_flip c
    rw [subsets_tapped n j c hc] at t
    exact t

end Threshold

/-- The definitions are nonempty: three channels, threshold two. There are three key parts. From
the first and third channels the key is reassembled; from the second alone it is not. -/
theorem demoThreshold :
    (threshold 3 1 (by decide)).m + 1 = 3 ∧
    recover (shareView (.cons true (.cons false (.cons true .nil)))
      (threshold 3 1 (by decide)).rows
      (split (0b101#3 : BitVec 3) (.cons 0b011#3 (.cons 0b110#3 .nil)))) = some 0b101#3 ∧
    recover (shareView (.cons false (.cons true (.cons false .nil)))
      (threshold 3 1 (by decide)).rows
      (split (0b101#3 : BitVec 3) (.cons 0b011#3 (.cons 0b110#3 .nil)))) = none := by
  decide

end Threshold
