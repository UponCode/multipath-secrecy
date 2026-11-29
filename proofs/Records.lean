import PacketLoss

set_option autoImplicit false

/-!
# A stream of records over data packets: the receiver checks order and the end of a record

The data game (`PacketLoss.lean`, `RetryData.lean`) answers a question about a single packet:
the receiver accepted, under a key piece, the same text that the sender sealed under the piece
with the same number, or a bad outcome occurred whose fraction is bounded. It says nothing about
the order of packets, about gaps, or about where a file ends: the adversary delivers packets in
any order, any number of times, or not at all.

This module describes a layer above packets. The sender cuts each record (file) into blocks and
puts into each block its sequence number in the whole stream and a flag "last block of the
record". The receiver collects the accepted blocks by numbers 0, 1, 2, ... up to the first
missing one and releases only those records for which all blocks up to the end flag have
arrived.

## What is proved

* `Records.released_sound`: if every accepted block is one of the sender's blocks (condition
  `auth`), then what the receiver releases is a prefix of the sender's list of records, for any
  order of arrival of the blocks, any repeats and any gaps. Under this condition every released
  record equals the one sent (the concatenation of its pieces), and the records come in the
  order of sending without gaps. Reordering, loss and repetition of blocks in transit give
  neither a truncated record, nor a record assembled from blocks out of order, nor a record
  ahead of the preceding ones. Blocks that the sender did not send are excluded by the
  condition `auth` itself, not by the theorem: examples `Records.foreign_block` and
  `Records.foreign_tail`.
* `Records.released_complete`: if, besides the condition `auth`, every block of the sender is
  accepted at least once (in any order, with any repeats), all records are released. Without
  `auth` this is false even when all blocks arrive: example `Records.foreign_block`.
* `Records.released_grows`: the arrival of new blocks does not change what has already been
  released; the output is only extended. The condition `auth` is not needed for this.
* `Records.decode_encode`: a block written into a fixed-length text (number, end flag, body
  length, body, zeros) is parsed back into the same block. `Records.texts_sound` and
  `Records.texts_complete` are the statements `released_sound` and `released_complete` for
  accepted texts.
* `Records.accepted_is_sealed`: if the packet check step `Confirm.Loss.checkCell` accepted the
  packet and did not mark a forgery, the plaintext equals the text that the sender sealed under
  the piece of this same cell (`cell.msg`). This is an unfolding of the definition of the
  forgery flag for a single check, with no probabilistic content. It is not formally connected
  with the condition `auth`.

## Assumptions

These stand in the statements.

* The condition `auth`: every accepted block is one of the sender's blocks. The theorems of
  this module do not depend on probabilities; forgery enters them only through this condition.
  For the data game, a bound on the fraction of the bad outcome is proved. That `auth` holds
  outside the bad outcome is not proved in this module: it has no translation of the game text
  (`BitVec d`) into bytes, no requirement that the sender seals only the codes `encode size b`
  of the blocks of its stream (in the game the messages are chosen by the adversary), and no
  induction over the game from "no bad outcome" to every accepted text; there is only the step
  for a single check (`accepted_is_sealed`). These three links are proved in `Publish.lean`
  (`Retry.Publish.publish_le_bad`) for the game with confirmation at delivery of an attempt,
  without restarts, in one direction.
* One stream per session and per direction: block numbers are counted from zero, and all the
  blocks that the sender sealed in this session in this direction are blocks of one list of
  records. The sender does not put one number on two different blocks, including on
  resending and after its own restart. The stream does not continue into the next session:
  there the numbers start again from zero. If blocks of another stream are sent under the keys
  of the same session, the condition `auth` does not hold, and the output may be wrong.
* For each number the receiver takes the first accepted block. Under the condition `auth` all
  accepted blocks with the same number are equal, so the choice does not matter.
* The receiver is described by a function of the whole list of accepted blocks. A restart of
  the receiver that loses this list is outside the model.
* Encoding: the block number is less than `2^32`, the body is shorter than `2^15` bytes and,
  together with the six header bytes, fits into the text.

## What is not here

* Delivery: if a block did not arrive, its record and all following ones are not released. An
  adversary that can bring the receiver a packet under the piece of a block before the sender
  does burns that piece with one packet, and the stream stops.
* Secrecy of the content: it is not claimed here; in the data game it concerns individual
  texts. From the number of packets the length of the records is visible to within `size - 6`
  bytes per block; the time of sending and the moment the stream stops are also visible.
* Confirmation to the sender that a record has been released.
-/

namespace Records

open KeyUse (Packet openPacket verify)
open Confirm.Loss (Cell checkCell)

/-! ## Definitions -/

/-- A block of the stream: its sequence number in the whole stream, the flag of the last block
of a record, the body. -/
structure Block (α : Type) where
  seq : Nat
  last : Bool
  body : List α
deriving DecidableEq

/-- The first accepted block with number `i`. -/
def pick {α : Type} (i : Nat) : List (Block α) → Option (Block α)
  | [] => none
  | b :: bs => if b.seq = i then some b else pick i bs

/-- The accepted blocks in a row by numbers, starting at `i`, up to the first missing one; at
most `fuel` blocks. -/
def collect {α : Type} (ins : List (Block α)) : Nat → Nat → List (Block α)
  | 0, _ => []
  | fuel+1, i =>
    match pick i ins with
    | none => []
    | some b => b :: collect ins fuel (i+1)

/-- The accepted blocks in a row by numbers from zero. More than `ins.length` blocks cannot
be collected in a row: there are no more blocks with distinct numbers than were accepted
(`enough`). -/
def run {α : Type} (ins : List (Block α)) : List (Block α) := collect ins ins.length 0

/-- Records from blocks in a row: the bodies are concatenated up to the block with the end
flag. Blocks after the last end flag do not form a record and are discarded. `acc` is the
already concatenated beginning of the current record. -/
def cut {α : Type} : List α → List (Block α) → List (List α)
  | _, [] => []
  | acc, b :: bs => if b.last then (acc ++ b.body) :: cut [] bs else cut (acc ++ b.body) bs

/-- What the receiver releases for the list of accepted blocks `ins` (in order of
arrival). -/
def released {α : Type} (ins : List (Block α)) : List (List α) := cut [] (run ins)

/-- The blocks of one record without numbers: the bodies are the pieces of the record, the end
flag is on the last one. A record without pieces gives one empty block with the end flag. -/
def frameRecord {α : Type} : List (List α) → List (Bool × List α)
  | [] => [(true, [])]
  | [c] => [(true, c)]
  | c :: c' :: cs => (false, c) :: frameRecord (c' :: cs)

/-- Numbering of blocks in a row, starting at `i`. -/
def number {α : Type} : Nat → List (Bool × List α) → List (Block α)
  | _, [] => []
  | i, (l, c) :: rest => ⟨i, l, c⟩ :: number (i+1) rest

/-- The sender's blocks for a list of records; each record is given by its pieces. The
receiver releases the concatenation of the pieces, so the records `[]`, `[[]]` and `[[], []]`
are indistinguishable after release. -/
def sent {α : Type} (files : List (List (List α))) : List (Block α) :=
  number 0 (files.flatMap frameRecord)

/-- The list of blocks is numbered in order from zero. -/
abbrev Numbered {α : Type} (bs : List (Block α)) : Prop :=
  ∀ (k : Nat) (b : Block α), bs[k]? = some b → b.seq = k

/-! ## Examples -/

/-- Example: two records, the first of two pieces, the second empty. The sender's blocks
arrived in reverse order, the last one twice; both records are released. -/
theorem stream_example :
    released (⟨2, true, []⟩ :: (sent [[[1, 2], [3]], []]).reverse : List (Block Nat)) =
      [[1, 2, 3], []] := by decide

/-- Boundary example: without the block with number 1, neither the first nor the second record
is released, although the second arrived whole. -/
theorem missing_block :
    released ([⟨0, false, [1, 2]⟩, ⟨2, true, []⟩] : List (Block Nat)) = [] := by decide

/-- Boundary example for the condition `auth`: a block that the sender did not send arrived
before the block with the same number. A foreign record `[9]` is released, followed by a stub
`[3]` of the sender's record, although all of the sender's blocks arrived. The condition "every
accepted block is a block of the sender" in the theorems below is not superfluous. -/
theorem foreign_block :
    released (⟨0, true, [9]⟩ :: sent [[[1, 2], [3]]] : List (Block Nat)) = [[9], [3]] := by
  decide

/-- Another boundary example for the condition `auth`: a foreign block with a number that the
sender did not occupy adds a foreign record to the output. -/
theorem foreign_tail :
    released (sent [[[1]]] ++ [⟨1, true, [7]⟩] : List (Block Nat)) = [[1], [7]] := by decide

/-! ## Only a prefix of what was sent is released -/

section Stream

variable {α : Type}

/-- The block found is accepted and has the requested number. -/
theorem pick_spec : ∀ (ins : List (Block α)) (i : Nat) (b : Block α),
    pick i ins = some b → b ∈ ins ∧ b.seq = i
  | [], _, _, h => nomatch h
  | a :: as, i, b, h => by
    by_cases e : a.seq = i
    · have h' : some a = some b := by
        have u : pick i (a :: as) = some a := ite_eq_left e
        rw [u] at h
        exact h
      have ab : a = b := Option.some.inj h'
      rw [← ab]
      exact ⟨List.mem_cons_self, e⟩
    · have u : pick i (a :: as) = pick i as := ite_eq_right e
      rw [u] at h
      have r := pick_spec as i b h
      exact ⟨List.mem_cons_of_mem a r.1, r.2⟩

/-- If no block is found, there are no accepted blocks with this number. -/
theorem pick_none : ∀ (ins : List (Block α)) (i : Nat), pick i ins = none →
    ∀ b, b ∈ ins → b.seq ≠ i
  | [], _, _, _, hb => nomatch hb
  | a :: as, i, h, b, hb => by
    by_cases e : a.seq = i
    · have u : pick i (a :: as) = some a := ite_eq_left e
      rw [u] at h
      exact nomatch h
    · have u : pick i (a :: as) = pick i as := ite_eq_right e
      rw [u] at h
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]
        exact e
      · exact pick_none as i h b hb

/-- After numbering from `i`, the block at place `k` has number `i + k`. -/
theorem number_seq : ∀ (s : List (Bool × List α)) (i k : Nat) (b : Block α),
    (number i s)[k]? = some b → b.seq = i + k
  | [], _, _, _, h => nomatch h
  | (l, c) :: rest, i, 0, b, h => by
    have e : (⟨i, l, c⟩ : Block α) = b := Option.some.inj h
    rw [← e]
    rfl
  | (_, _) :: rest, i, k+1, b, h => by
    have r := number_seq rest (i+1) k b h
    omega

/-- The sender's blocks are numbered in order from zero. -/
theorem sent_numbered (files : List (List (List α))) : Numbered (sent files) := by
  intro k b h
  have r := number_seq _ 0 k b h
  omega

/-- In a numbered list the block with number `i` stands at place `i`. -/
theorem numbered_drop (snt : List (Block α)) (num : Numbered snt) (b : Block α) (i : Nat)
    (mem : b ∈ snt) (seq : b.seq = i) : snt.drop i = b :: snt.drop (i+1) := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have e : k = i := by rw [← seq]; exact (num k b hk).symm
  rw [e] at hk
  obtain ⟨lt, at_i⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.drop_eq_getElem_cons lt, at_i]

/-- What is collected in a row from number `i` is a prefix of what was sent from place `i`. -/
theorem collect_prefix (snt ins : List (Block α)) (num : Numbered snt)
    (auth : ∀ b, b ∈ ins → b ∈ snt) : ∀ (fuel i : Nat), collect ins fuel i <+: snt.drop i
  | 0, _ => List.nil_prefix
  | fuel+1, i => by
    cases hp : pick i ins with
    | none =>
      have u : collect ins (fuel+1) i = [] := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = []
        rw [hp]
      rw [u]
      exact List.nil_prefix
    | some b =>
      have u : collect ins (fuel+1) i = b :: collect ins fuel (i+1) := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = _
        rw [hp]
      have sp := pick_spec ins i b hp
      rw [u, numbered_drop snt num b i (auth b sp.1) sp.2]
      exact (List.prefix_cons_inj b).mpr (collect_prefix snt ins num auth fuel (i+1))

/-- If every accepted block is one of the numbered blocks `snt`, then the blocks collected in
a row from zero are a prefix of `snt`. -/
theorem run_prefix (snt ins : List (Block α)) (num : Numbered snt)
    (auth : ∀ b, b ∈ ins → b ∈ snt) : run ins <+: snt :=
  collect_prefix snt ins num auth ins.length 0

/-- The records from a prefix of a list of blocks are a prefix of the records of the whole list. -/
theorem cut_prefix : ∀ (xs ys : List (Block α)) (acc : List α), xs <+: ys →
    cut acc xs <+: cut acc ys
  | [], _, _, _ => List.nil_prefix
  | b :: xs, [], _, h => by
    have len := h.length_le
    exact absurd len (by simp)
  | b :: xs, b' :: ys, acc, h => by
    have hh := List.cons_prefix_cons.mp h
    rw [← hh.1]
    by_cases l : b.last = true
    · have u1 : cut acc (b :: xs) = (acc ++ b.body) :: cut [] xs := ite_eq_left l
      have u2 : cut acc (b :: ys) = (acc ++ b.body) :: cut [] ys := ite_eq_left l
      rw [u1, u2]
      exact (List.prefix_cons_inj _).mpr (cut_prefix xs ys [] hh.2)
    · have u1 : cut acc (b :: xs) = cut (acc ++ b.body) xs := ite_eq_right l
      have u2 : cut acc (b :: ys) = cut (acc ++ b.body) ys := ite_eq_right l
      rw [u1, u2]
      exact cut_prefix xs ys _ hh.2

/-- The blocks of one record, followed by other blocks, give this record whole and then the
records from the remaining blocks. -/
theorem cut_frame : ∀ (cs : List (List α)) (acc : List α) (i : Nat)
    (rest : List (Bool × List α)),
    ∃ j, cut acc (number i (frameRecord cs ++ rest)) =
      (acc ++ cs.flatten) :: cut [] (number j rest)
  | [], acc, i, rest => ⟨i+1, by
      show (acc ++ []) :: cut [] (number (i+1) rest) = (acc ++ []) :: cut [] (number (i+1) rest)
      rfl⟩
  | [c], acc, i, rest => ⟨i+1, by
      show (acc ++ c) :: cut [] (number (i+1) rest) = (acc ++ (c ++ [])) :: _
      rw [List.append_nil]⟩
  | c :: c' :: cs, acc, i, rest => by
    obtain ⟨j, ih⟩ := cut_frame (c' :: cs) (acc ++ c) (i+1) rest
    refine ⟨j, ?_⟩
    show cut (acc ++ c) (number (i+1) (frameRecord (c' :: cs) ++ rest)) =
      (acc ++ (c ++ (c' :: cs).flatten)) :: cut [] (number j rest)
    rw [ih, List.append_assoc]

/-- From all of the sender's blocks exactly its records are obtained: each is the concatenation
of its pieces. -/
theorem cut_sent : ∀ (files : List (List (List α))) (i : Nat),
    cut [] (number i (files.flatMap frameRecord)) = files.map List.flatten
  | [], _ => rfl
  | f :: fs, i => by
    obtain ⟨j, e⟩ := cut_frame f [] i (fs.flatMap frameRecord)
    show cut [] (number i (frameRecord f ++ fs.flatMap frameRecord)) =
      f.flatten :: fs.map List.flatten
    rw [e, cut_sent fs j]
    rfl

/-- Order and integrity of records. The sender sent the records `files`, cut into pieces; the
receiver accepted the blocks `ins` in any order, with any repeats and gaps. If every accepted
block is one of the sender's blocks (`auth`), then the list of records released by the receiver
is a prefix of the sender's list of records: the records come in the order of sending, and each
released record equals the one sent, whole. The condition `auth` is the only place where
forgery participates; that it is violated no more often than the bounded fraction is not
asserted by this theorem. -/
theorem released_sound (files : List (List (List α))) (ins : List (Block α))
    (auth : ∀ b, b ∈ ins → b ∈ sent files) : released ins <+: files.map List.flatten := by
  have p := cut_prefix _ _ [] (run_prefix (sent files) ins (sent_numbered files) auth)
  rw [show cut [] (sent files) = files.map List.flatten from cut_sent files 0] at p
  exact p

/-! ## The output only grows -/

/-- A block found among the accepted ones is found also after new blocks arrive. -/
theorem pick_append : ∀ (ins more : List (Block α)) (i : Nat) (b : Block α),
    pick i ins = some b → pick i (ins ++ more) = some b
  | [], _, _, _, h => nomatch h
  | a :: as, more, i, b, h => by
    by_cases e : a.seq = i
    · have u : pick i (a :: as) = some a := ite_eq_left e
      have u' : pick i (a :: as ++ more) = some a := ite_eq_left e
      rw [u] at h
      rw [u', h]
    · have u : pick i (a :: as) = pick i as := ite_eq_right e
      have u' : pick i (a :: as ++ more) = pick i (as ++ more) := ite_eq_right e
      rw [u] at h
      rw [u']
      exact pick_append as more i b h

/-- What was collected in a row before new blocks arrived is a prefix of what is collected
after, if the fuel did not decrease. -/
theorem collect_grows (ins more : List (Block α)) : ∀ (fuel fuel' i : Nat), fuel ≤ fuel' →
    collect ins fuel i <+: collect (ins ++ more) fuel' i
  | 0, _, _, _ => List.nil_prefix
  | fuel+1, 0, _, le => absurd le (by omega)
  | fuel+1, fuel'+1, i, le => by
    cases hp : pick i ins with
    | none =>
      have u : collect ins (fuel+1) i = [] := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = []
        rw [hp]
      rw [u]
      exact List.nil_prefix
    | some b =>
      have u : collect ins (fuel+1) i = b :: collect ins fuel (i+1) := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = _
        rw [hp]
      have u' : collect (ins ++ more) (fuel'+1) i =
          b :: collect (ins ++ more) fuel' (i+1) := by
        show (match pick i (ins ++ more) with
          | none => []
          | some b => b :: collect (ins ++ more) fuel' (i+1)) = _
        rw [pick_append ins more i b hp]
      rw [u, u']
      exact (List.prefix_cons_inj b).mpr
        (collect_grows ins more fuel fuel' (i+1) (by omega))

/-- The output only grows: what the receiver released for the blocks `ins` remains a prefix
of what it will release after any new blocks `more` arrive. An already released record neither
changes nor disappears, whatever the new blocks are; the condition `auth` is not needed here. -/
theorem released_grows (ins more : List (Block α)) :
    released ins <+: released (ins ++ more) := by
  apply cut_prefix
  exact collect_grows ins more ins.length (ins ++ more).length 0
    (by rw [List.length_append]; omega)

/-! ## If everything arrived, everything is released -/

/-- If the accepted blocks include blocks with all numbers from `0` to `n - 1`, at least `n`
blocks are accepted. -/
theorem enough : ∀ (n : Nat) (ins : List (Block α)),
    (∀ k, k < n → ∃ b, b ∈ ins ∧ b.seq = k) → n ≤ ins.length
  | 0, _, _ => Nat.zero_le _
  | n+1, ins, h => by
    have small : n ≤ (ins.filter fun b => decide (b.seq ≠ n)).length := by
      apply enough n
      intro k lt
      obtain ⟨b, hb, hs⟩ := h k (by omega)
      exact ⟨b, List.mem_filter.mpr ⟨hb, by simp; omega⟩, hs⟩
    obtain ⟨b, hb, hs⟩ := h n (by omega)
    have lt : (ins.filter fun b => decide (b.seq ≠ n)).length < ins.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨b, hb, by simp [hs]⟩
    omega

/-- If a block with number `i` is accepted, the search by number `i` finds something. -/
theorem pick_some (ins : List (Block α)) (i : Nat) (b : Block α) (mem : b ∈ ins)
    (seq : b.seq = i) : ∃ b', pick i ins = some b' := by
  cases hp : pick i ins with
  | some b' => exact ⟨b', rfl⟩
  | none => exact absurd seq (pick_none ins i hp b mem)

/-- If all blocks of `snt`, and only they, are accepted, collection in a row from number `i`
with enough fuel gives the whole rest of `snt` from place `i`. -/
theorem collect_all (snt ins : List (Block α)) (num : Numbered snt)
    (auth : ∀ b, b ∈ ins → b ∈ snt) (all : ∀ b, b ∈ snt → b ∈ ins) :
    ∀ (fuel i : Nat), snt.length ≤ i + fuel → collect ins fuel i = snt.drop i
  | 0, i, le => (List.drop_eq_nil_of_le (by omega)).symm
  | fuel+1, i, le => by
    by_cases lt : i < snt.length
    · have at_i : snt[i]? = some snt[i] := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
      have mem : snt[i] ∈ snt := List.mem_iff_getElem?.mpr ⟨i, at_i⟩
      obtain ⟨b, hp⟩ := pick_some ins i snt[i] (all _ mem) (num i _ at_i)
      have sp := pick_spec ins i b hp
      have u : collect ins (fuel+1) i = b :: collect ins fuel (i+1) := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = _
        rw [hp]
      rw [u, numbered_drop snt num b i (auth b sp.1) sp.2,
        collect_all snt ins num auth all fuel (i+1) (by omega)]
    · have hn : pick i ins = none := by
        cases hp : pick i ins with
        | none => rfl
        | some b =>
          have sp := pick_spec ins i b hp
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (auth b sp.1)
          have e : k = i := by rw [← sp.2]; exact (num k b hk).symm
          rw [e] at hk
          obtain ⟨lt', _⟩ := List.getElem?_eq_some_iff.mp hk
          exact absurd lt' lt
      have u : collect ins (fuel+1) i = [] := by
        show (match pick i ins with
          | none => []
          | some b => b :: collect ins fuel (i+1)) = []
        rw [hn]
      rw [u]
      exact (List.drop_eq_nil_of_le (by omega)).symm

/-- Completeness. If every accepted block is one of the sender's blocks and every block of the
sender is accepted at least once (in any order, with any repeats), the receiver releases all
of the sender's records. -/
theorem released_complete (files : List (List (List α))) (ins : List (Block α))
    (auth : ∀ b, b ∈ ins → b ∈ sent files) (all : ∀ b, b ∈ sent files → b ∈ ins) :
    released ins = files.map List.flatten := by
  have num := sent_numbered files
  have le : (sent files).length ≤ ins.length := by
    apply enough
    intro k lt
    have at_k : (sent files)[k]? = some (sent files)[k] :=
      List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
    exact ⟨_, all _ (List.mem_iff_getElem?.mpr ⟨k, at_k⟩), num k _ at_k⟩
  have r : run ins = sent files :=
    collect_all (sent files) ins num auth all ins.length 0 (by omega)
  show cut [] (run ins) = _
  rw [r]
  exact cut_sent files 0

end Stream

/-! ## A block in a fixed-length text -/

section Bytes

/-- A block as a text of `size` bytes: the block number in four bytes, most significant first;
two bytes of body length, with the end-of-record flag in the high bit of the first of them;
the body; zeros up to length `size`. If the body is longer than `size - 6`, the text is longer
than `size`. The number is written modulo `2^32`; for a body of `2^15` bytes or more the high
length byte touches the end flag bit. Therefore `decode_encode` requires a number less than
`2^32` and a body shorter than `2^15` bytes. -/
def encode (size : Nat) (b : Block (BitVec 8)) : List (BitVec 8) :=
  BitVec.ofNat 8 (b.seq / 256 / 256 / 256) :: BitVec.ofNat 8 (b.seq / 256 / 256) ::
    BitVec.ofNat 8 (b.seq / 256) :: BitVec.ofNat 8 b.seq ::
    BitVec.ofNat 8 ((if b.last then 128 else 0) + b.body.length / 256) ::
    BitVec.ofNat 8 b.body.length ::
    (b.body ++ List.replicate (size - 6 - b.body.length) 0)

/-- Parsing a text. Rejected are a text of the wrong length, a body length larger than the
space, and nonzero bytes after the body. -/
def decode (size : Nat) : List (BitVec 8) → Option (Block (BitVec 8))
  | s3 :: s2 :: s1 :: s0 :: f1 :: f0 :: rest =>
    if rest.length + 6 = size ∧ (f1.toNat % 128) * 256 + f0.toNat ≤ rest.length ∧
        rest.drop ((f1.toNat % 128) * 256 + f0.toNat) =
          List.replicate (rest.length - ((f1.toNat % 128) * 256 + f0.toNat)) 0 then
      some ⟨((s3.toNat * 256 + s2.toNat) * 256 + s1.toNat) * 256 + s0.toNat,
        decide (128 ≤ f1.toNat), rest.take ((f1.toNat % 128) * 256 + f0.toNat)⟩
    else none
  | _ => none

/-- Blocks parsed from the accepted texts; a text that does not parse is skipped. -/
def parsed (size : Nat) (texts : List (List (BitVec 8))) : List (Block (BitVec 8)) :=
  texts.filterMap (decode size)

/-- Example: block number 70000, last in its record, a body of three bytes, a text of 12
bytes. -/
theorem encode_example :
    encode 12 ⟨70000, true, [1, 2, 3]⟩ = [0, 1, 17, 112, 128, 3, 1, 2, 3, 0, 0, 0] := by
  decide

/-- Boundary example: a nonzero byte after the body is rejected. -/
theorem decode_padding :
    decode 12 [0, 1, 17, 112, 128, 3, 1, 2, 3, 0, 0, 1] = none := by decide

/-- Boundary example for the condition `fit`: a body of three bytes does not fit into a text
of eight bytes, and the code of such a block does not parse. -/
theorem decode_overflow : decode 8 (encode 8 ⟨0, true, [1, 2, 3]⟩) = none := by decide

/-- Boundary example: a text of the wrong length is rejected. -/
theorem decode_length : decode 12 [0, 0, 0, 0, 128, 0] = none := by decide

/-- Boundary example for the condition `hs`: the number `2^32` is written as number 0. -/
theorem decode_wrap :
    decode 12 (encode 12 ⟨4294967296, true, []⟩) = some ⟨0, true, []⟩ := by decide

/-- Example: the codes of the blocks of one record arrived in reverse order; the whole record
is released. -/
theorem texts_example :
    released (parsed 9 ((sent [[[1, 2], [3]]]).reverse.map (encode 9))) = [[1, 2, 3]] := by
  decide

/-- The value of a byte written from a number. -/
theorem byte_val (x : Nat) : (BitVec.ofNat 8 x).toNat = x % 256 := by
  rw [BitVec.toNat_ofNat]

/-- A number less than `2^32` is recovered from its four bytes. -/
theorem four_bytes (n : Nat) (top : n / 256 / 256 / 256 < 256) :
    ((n / 256 / 256 / 256 % 256 * 256 + n / 256 / 256 % 256) * 256 + n / 256 % 256) * 256 +
      n % 256 = n := by
  omega

/-- Parsing a written block returns the same block if the number is less than `2^32` and the
body is shorter than `2^15` bytes and, together with the six header bytes, fits into the
text. -/
theorem decode_encode (size : Nat) (b : Block (BitVec 8)) (hs : b.seq < 4294967296)
    (fit : b.body.length + 6 ≤ size) (short : b.body.length < 32768) :
    decode size (encode size b) = some b := by
  obtain ⟨seq, last, body⟩ := b
  have hs' : seq < 4294967296 := hs
  have fit' : body.length + 6 ≤ size := fit
  have short' : body.length < 32768 := short
  have f1 : (BitVec.ofNat 8 ((if last then 128 else 0) + body.length / 256)).toNat =
      (if last then 128 else 0) + body.length / 256 := by
    rw [byte_val]
    cases last <;> simp <;> omega
  have len : ((BitVec.ofNat 8 ((if last then 128 else 0) + body.length / 256)).toNat % 128) * 256
      + (BitVec.ofNat 8 body.length).toNat = body.length := by
    rw [f1, byte_val]
    cases last <;> simp <;> omega
  have flag : decide (128 ≤ (BitVec.ofNat 8 ((if last then 128 else 0) +
      body.length / 256)).toNat) = last := by
    rw [f1]
    cases last <;> simp <;> omega
  have top : seq / 256 / 256 / 256 < 256 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul hs'
  have sv : (((BitVec.ofNat 8 (seq / 256 / 256 / 256)).toNat * 256 +
      (BitVec.ofNat 8 (seq / 256 / 256)).toNat) * 256 + (BitVec.ofNat 8 (seq / 256)).toNat) * 256 +
      (BitVec.ofNat 8 seq).toNat = seq := by
    rw [byte_val, byte_val, byte_val, byte_val]
    exact four_bytes seq top
  have rl : (body ++ List.replicate (size - 6 - body.length) (0 : BitVec 8)).length =
      body.length + (size - 6 - body.length) := by
    rw [List.length_append, List.length_replicate]
  simp only [encode, decode]
  rw [len, sv, flag, rl, List.take_left, List.drop_left]
  have cond : body.length + (size - 6 - body.length) + 6 = size ∧
      body.length ≤ body.length + (size - 6 - body.length) ∧
      List.replicate (size - 6 - body.length) (0 : BitVec 8) =
        List.replicate (body.length + (size - 6 - body.length) - body.length) 0 := by
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
  rw [ite_eq_left cond]

/-- Order and integrity of records at the level of texts. The receiver accepted the texts
`texts` in any order, with repeats and gaps, and parsed them; a text that does not parse is
skipped. If every accepted text is the code `encode size b` of one of the sender's blocks
(`auth`), and every block of the sender has a number less than `2^32` and a body shorter than
`2^15` bytes that together with the six header bytes is no longer than `size` (`fits`), then
what the receiver releases is a prefix of the sender's list of records. -/
theorem texts_sound (size : Nat) (files : List (List (List (BitVec 8))))
    (texts : List (List (BitVec 8)))
    (fits : ∀ b, b ∈ sent files →
      b.seq < 4294967296 ∧ b.body.length + 6 ≤ size ∧ b.body.length < 32768)
    (auth : ∀ t, t ∈ texts → ∃ b, b ∈ sent files ∧ t = encode size b) :
    released (parsed size texts) <+: files.map List.flatten := by
  apply released_sound
  intro b hb
  obtain ⟨t, ht, hd⟩ := List.mem_filterMap.mp hb
  obtain ⟨b0, hb0, e⟩ := auth t ht
  have f := fits b0 hb0
  rw [e, decode_encode size b0 f.1 f.2.1 f.2.2] at hd
  rw [← Option.some.inj hd]
  exact hb0

/-- Completeness at the level of texts: if, in addition to the conditions of `texts_sound`, the
code `encode size b` of every block of the sender is accepted, the receiver releases all of
the sender's records. -/
theorem texts_complete (size : Nat) (files : List (List (List (BitVec 8))))
    (texts : List (List (BitVec 8)))
    (fits : ∀ b, b ∈ sent files →
      b.seq < 4294967296 ∧ b.body.length + 6 ≤ size ∧ b.body.length < 32768)
    (auth : ∀ t, t ∈ texts → ∃ b, b ∈ sent files ∧ t = encode size b)
    (all : ∀ b, b ∈ sent files → encode size b ∈ texts) :
    released (parsed size texts) = files.map List.flatten := by
  apply released_complete
  · intro b hb
    obtain ⟨t, ht, hd⟩ := List.mem_filterMap.mp hb
    obtain ⟨b0, hb0, e⟩ := auth t ht
    have f := fits b0 hb0
    rw [e, decode_encode size b0 f.1 f.2.1 f.2.2] at hd
    rw [← Option.some.inj hd]
    exact hb0
  · intro b hb
    have f := fits b hb
    exact List.mem_filterMap.mpr ⟨encode size b, all b hb, decode_encode size b f.1 f.2.1 f.2.2⟩

end Bytes

/-! ## Connection with the game: one check step -/

section Bridge

variable {d v : Nat}

/-- The packet check step `Confirm.Loss.checkCell`. If the receiver accepted the packet and the
step did not mark a forgery, then the receiver had a piece, and the plaintext it opened equals
`cell.msg`, that is, the text that the sender sealed with its piece of this cell (`sendCell`
writes `msg` at most once). This is an unfolding of the definition of the forgery flag, with no
probabilistic content. It is a statement about a single step: neither the cell number nor the
game state takes part in it. -/
theorem accepted_is_sealed (h : BitVec d → BitVec v) (p : Packet d v) (cell : Cell d v)
    (clean : (checkCell h p cell).1 = (true, false)) :
    ∃ k x, cell.rcv = some k ∧ openPacket h k p = some x ∧ cell.msg = some x := by
  cases hr : cell.rcv with
  | none =>
    have u : (checkCell h p cell).1 = (false, false) := by
      unfold checkCell
      rw [hr]
    rw [u] at clean
    exact nomatch clean
  | some k =>
    have u : (checkCell h p cell).1 = (verify h k p, verify h k p && (match cell.msg with
        | none => true
        | some x => decide (p.1 ^^^ KeyGrowth.outOf k ≠ x))) := by
      unfold checkCell
      rw [hr]
      rfl
    rw [u] at clean
    have ok : verify h k p = true := congrArg Prod.fst clean
    have flag := congrArg Prod.snd clean
    rw [ok] at flag
    cases hm : cell.msg with
    | none =>
      rw [hm] at flag
      exact nomatch flag
    | some x =>
      rw [hm] at flag
      have e : p.1 ^^^ KeyGrowth.outOf k = x := by
        have f : decide (p.1 ^^^ KeyGrowth.outOf k ≠ x) = false := flag
        exact Decidable.not_not.mp (of_decide_eq_false f)
      refine ⟨k, x, rfl, ?_, rfl⟩
      unfold openPacket
      rw [ite_eq_left ok, e]

end Bridge

end Records
