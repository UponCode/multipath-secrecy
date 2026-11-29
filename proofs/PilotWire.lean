import Devices

set_option autoImplicit false

/-!
# Four-byte names and values of one round for the OEM bench

The profile of one session uses eight roots and four bytes per name in network order.
A deep name may not fit. The device checks that there is room for both children before the
attempt starts. The code refers only to the given session; the environment distinguishes
sessions separately. For honest delivery the split, the tags, the response and the opening of
the data use the V4 definitions. With a common initial mask value, any sequential honest path
through the chosen children is also checked. Branching schedules with deferred responses are
not part of this path.
-/

namespace Retry.Pilot

open Retry.Devices (Name)

/-- The index of the initial mask in the session. -/
def rootIndex : Name → Nat
  | .root i => i
  | .kid p _ => rootIndex p

/-- The profile has eight roots. Each next bit of the path is appended on the right. -/
def rank : Name → Nat
  | .root i => 8 + i
  | .kid p b => 2 * rank p + b.toNat

/-- The inverse transformation for numbers from 8. The external decoder checks the lower bound. -/
def nameAt (n : Nat) : Name :=
  if n < 16 then .root (n - 8)
  else .kid (nameAt (n / 2)) (decide (n % 2 = 1))
termination_by n
decreasing_by omega

/-- Base-256 digits, starting from the low byte. -/
def lowBytes : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | k + 1, n => BitVec.ofNat 8 n :: lowBytes k (n / 256)

/-- The value of a list of bytes, starting from the low byte. -/
def lowValue : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * lowValue bs

/-- A name in the packet takes four bytes, the high byte first. The encoding is partial. -/
def encodeName (x : Name) : Option (List (BitVec 8)) :=
  if rootIndex x < 8 ∧ rank x < 2^32 then some (lowBytes 4 (rank x)).reverse else none

/-- Exactly four bytes and a number from 8. Other inputs are rejected. -/
def decodeName (bs : List (BitVec 8)) : Option Name :=
  let n := lowValue bs.reverse
  if bs.length = 4 ∧ 8 ≤ n then some (nameAt n) else none

/-- The depth of a name in the tree of one initial mask. -/
def depth : Name → Nat
  | .root _ => 0
  | .kid p _ => depth p + 1

/-- How many of the spent names have the given four-byte representation. -/
def wireCount (bs : List (BitVec 8)) : List Name → Nat
  | [] => 0
  | x :: xs => (if encodeName x = some bs then 1 else 0) + wireCount bs xs

/-- The full output of one attempt before the split into material for the data, the response and
the two masks. -/
abbrev Raw (d v c w : Nat) := BitVec (((d + v) + c) + (w + w))

/-- The values extracted by one device from a locally received output. -/
structure Material (d v c w : Nat) where
  chunk : BitVec (d + v)
  ack : BitVec c
  first : BitVec w
  second : BitVec w
deriving DecidableEq

/-- The split into fields from the game V4.2. -/
def derive {d v c w : Nat} (raw : Raw d v c w) : Material d v c w :=
  let out := KeyGrowth.outOf raw
  ⟨Retry.Data.chunkOf out, Retry.Data.confOf out, Retry.maskOne raw, Retry.maskTwo raw⟩

/-- Bob reconstructs the output from the shares and checks the tag with his mask, before the
fields are issued. -/
def receive {d v c w m : Nat} (hash : Raw d v c w → BitVec w) (pad : BitVec w)
    (shares : WC.Tape (Raw d v c w) (m + 1)) (t : BitVec w) : Option (Material d v c w) :=
  let raw := Multipath.combine shares
  if WC.tag hash pad raw = t then some (derive raw) else none


/-- Bob in the profile with a split tag (`IC-PILOT-3`): reconstructs the output from the shares
of the value and the tag from the shares of the tag, and checks the tag with his mask, before
the fields are issued. There is no open tag. -/
def receiveVeiled {d v c w m : Nat} (hash : Raw d v c w → BitVec w) (pad : BitVec w)
    (shares : WC.Tape (Raw d v c w) (m + 1)) (tags : WC.Tape (BitVec w) (m + 1)) :
    Option (Material d v c w) :=
  receive hash pad shares (Multipath.combine tags)

/-- The roots from 0 to 7 at depth k occupy the range [8·2^k, 16·2^k). -/
theorem rank_bounds (x : Name) (h : rootIndex x < 8) :
    8 * 2^depth x ≤ rank x ∧ rank x < 16 * 2^depth x := by
  induction x with
  | root i => simp only [depth, rank, Nat.pow_zero, Nat.mul_one]; change i < 8 at h; omega
  | kid p b ih =>
    have hp := ih h
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [rank, depth, Nat.pow_succ]
    omega

private theorem rank_ge (x : Name) : 8 ≤ rank x := by
  induction x with
  | root i => simp [rank]
  | kid p b ih => cases b <;> simp only [rank, Bool.toNat] <;> omega

private theorem nameAt_rank (x : Name) (h : rootIndex x < 8) : nameAt (rank x) = x := by
  induction x with
  | root i =>
    change i < 8 at h
    rw [rank, nameAt, ite_eq_left (by omega)]
    congr 1 <;> omega
  | kid p b ih =>
    have ge := rank_ge p
    have hp := ih h
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hd : (2 * rank p + b.toNat) / 2 = rank p := by omega
    have bit : decide ((2 * rank p + b.toNat) % 2 = 1) = b := by
      cases b with
      | false =>
        change decide ((2 * rank p + 0) % 2 = 1) = false
        have he : (2 * rank p + 0) % 2 = 0 := by omega
        rw [he]; rfl
      | true =>
        change decide ((2 * rank p + 1) % 2 = 1) = true
        have he : (2 * rank p + 1) % 2 = 1 := by omega
        rw [he]; rfl
    rw [rank, nameAt, ite_eq_right (by omega), hd, hp, bit]

/-- Parsing an arbitrary number from 8 recovers an admissible root and the same number. -/
theorem nameAt_spec (n : Nat) (h : 8 ≤ n) : rootIndex (nameAt n) < 8 ∧ rank (nameAt n) = n := by
  rw [nameAt]
  split
  · simp only [rootIndex, rank]; omega
  · have ih := nameAt_spec (n / 2) (by omega)
    simp only [rootIndex, rank]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    by_cases odd : n % 2 = 1 <;> simp [odd, Bool.toNat] <;> omega
termination_by n
decreasing_by omega

private theorem low_length (k n : Nat) : (lowBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [lowBytes, ih]

private theorem value_lt (bs : List (BitVec 8)) : lowValue bs < 256^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    simp only [lowValue, List.length_cons, Nat.pow_succ]
    omega

private theorem value_bytes (k n : Nat) (h : n < 256^k) : lowValue (lowBytes k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at h; change 0 = n; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hd : n / 256 < 256^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    simp only [lowBytes, lowValue, BitVec.toNat_ofNat, ih _ hd]
    change n % 256 + 256 * (n / 256) = n
    omega

private theorem bytes_value (bs : List (BitVec 8)) : lowBytes bs.length (lowValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    simp only [List.length_cons, lowValue, lowBytes, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      change (b.toNat + 256 * lowValue bs) % 256 = b.toNat
      omega
    · have hd : (b.toNat + 256 * lowValue bs) / 256 = lowValue bs := by omega
      rw [hd, ih]

/-- Any successfully written name decodes back into the same name V4.2. -/
theorem decode_encode (x : Name) (bs : List (BitVec 8)) (h : encodeName x = some bs) :
    decodeName bs = some x := by
  unfold encodeName at h
  split at h
  next ok =>
    cases h
    have hn : rank x < 256^4 := ok.2
    simp [decodeName, low_length, value_bytes 4 _ hn, rank_ge, nameAt_rank x ok.1]
  next => contradiction

/-- For any accepted bytes exactly their canonical encoding exists. -/
theorem encode_decode (bs : List (BitVec 8)) (x : Name) (h : decodeName bs = some x) :
    encodeName x = some bs := by
  unfold decodeName at h
  dsimp only at h
  split at h
  next ok =>
    cases h
    have spec := nameAt_spec _ ok.2
    have len : bs.reverse.length = 4 := by simpa using ok.1
    have small := value_lt bs.reverse
    rw [len] at small
    have hr : lowValue bs.reverse < 2^32 := small
    have hb := bytes_value bs.reverse
    rw [len] at hb
    simp [encodeName, spec.1, spec.2, hr, hb]
  next => contradiction

/-- Two names with one successful four-byte code coincide. -/
theorem wire_injective (x y : Name) (bs : List (BitVec 8))
    (hx : encodeName x = some bs) (hy : encodeName y = some bs) : x = y := by
  exact Option.some.inj ((decode_encode x bs hx).symm.trans (decode_encode y bs hy))

/-- For an admissible root both children fit into the field exactly when the parent's number is
below 2^31. -/
theorem children_fit (x : Name) : (rank (.kid x false) < 2^32 ∧ rank (.kid x true) < 2^32) ↔
    rank x < 2^31 := by
  change (2 * rank x + 0 < 2^32 ∧ 2 * rank x + 1 < 2^32) ↔ rank x < 2^31
  omega

private theorem wire_count_eq (bs : List (BitVec 8)) (xs : List Name) :
    wireCount bs xs = (decodeName bs).elim 0 (fun x => Devices.occurs x xs) := by
  cases h : decodeName bs with
  | none =>
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have no : encodeName y ≠ some bs := fun e => by
        have bad := decode_encode y bs e
        rw [h] at bad
        contradiction
      simp [wireCount, no, ih]
  | some x =>
    have hx := encode_decode bs x h
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      by_cases eq : y = x
      · subst y; simp [wireCount, Devices.occurs, hx, ih]
      · have no : encodeName y ≠ some bs := fun e => eq (wire_injective y x bs e hx)
        simp [wireCount, Devices.occurs, eq, no, ih]

/-- For any byte field and any local inputs of V4.2, each side spends a mask with this
representation at most once in the given session. -/
theorem wire_mask_once (bs : List (BitVec 8)) (a : Devices.LAlice) (xs : List Devices.AIn)
    (b : Devices.LBob) (ys : List Devices.BIn) :
    wireCount bs (Devices.collect Devices.stepA Devices.useLA a xs) ≤ 1 ∧
      wireCount bs (Devices.collect Devices.stepB Devices.useLB b ys) ≤ 1 := by
  rw [wire_count_eq, wire_count_eq]
  cases h : decodeName bs with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some x => exact ⟨Devices.alice_name_once a xs x, Devices.bob_name_once b ys x⟩

/-- With a common mask, the same hash function and delivery of all shares and the tag without
change, Bob independently obtains the same values of the piece, the confirmation and the two
child masks. -/
theorem receive_honest {d v c w m : Nat} (hash : Raw d v c w → BitVec w) (pad : BitVec w)
    (raw : Raw d v c w) (masks : WC.Tape (Raw d v c w) m) :
    receive hash pad (Multipath.split raw masks) (WC.tag hash pad raw) = some (derive raw) := by
  simp [receive, Multipath.combine_split]

/-- The same in the profile with a split tag: with a common mask, the same hash function and
delivery of all shares of the value and all shares of the tag without change, Bob obtains the
same values. The masks splitting the value and the masks splitting the tag are arbitrary. -/
theorem receiveVeiled_honest {d v c w m : Nat} (hash : Raw d v c w → BitVec w) (pad : BitVec w)
    (raw : Raw d v c w) (masks : WC.Tape (Raw d v c w) m) (tmasks : WC.Tape (BitVec w) m) :
    receiveVeiled hash pad (Multipath.split raw masks)
        (Multipath.split (WC.tag hash pad raw) tmasks) = some (derive raw) := by
  simp [receiveVeiled, receive, Multipath.combine_split]

/-- For any message and any tapes of one honest round, Bob's response coincides with the expected
one, and Alice's packet, checked and opened with Bob's piece, gives exactly the original
text. -/
theorem packet_after_honest_round {d v c w m : Nat} (hash : Raw d v c w → BitVec w)
    (pad : BitVec w) (raw : Raw d v c w) (masks : WC.Tape (Raw d v c w) m)
    (dh : BitVec d → BitVec v) (msg : BitVec d) :
    ((receive hash pad (Multipath.split raw masks) (WC.tag hash pad raw)).bind (fun got =>
      if got.ack = (derive raw).ack then
        KeyUse.openPacket dh got.chunk (KeyUse.sealPacket dh (derive raw).chunk msg)
      else none)) = some msg := by
  rw [receive_honest]
  simp [KeyUse.open_seal]


/-- One honest attempt of the path. The next one uses one of the two fresh masks. -/
structure Hop (d v c w m : Nat) where
  raw : Raw d v c w
  masks : WC.Tape (Raw d v c w) m
  second : Bool
  message : BitVec d

/-- An attempt can be started and the names of both its children can be encoded. -/
def canStart (x : Name) : Bool := decide (rootIndex x < 8 ∧ rank x < 2^31)

/-- For an admissible root a name fits into four bytes up to and including depth 28. -/
theorem encodable_depth (x : Name) (ok : rootIndex x < 8) : rank x < 2^32 ↔ depth x ≤ 28 := by
  have bounds := rank_bounds x ok
  constructor
  · intro small
    by_cases shallow : depth x ≤ 28
    · exact shallow
    · have grows : 2^29 ≤ 2^depth x := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · intro shallow
    have grows : 2^depth x ≤ 2^28 := Nat.pow_le_pow_right (by decide) shallow
    omega

/-- For an admissible root a round with two addressable children can be started up to
depth 27. -/
theorem parent_depth (x : Name) (ok : rootIndex x < 8) : canStart x = true ↔ depth x < 28 := by
  have child := encodable_depth (.kid x true) ok
  change (2 * rank x + 1 < 2^32 ↔ depth x + 1 ≤ 28) at child
  simp [canStart, ok]
  omega

/-- The address space of the profile suffices for all parents of this path. -/
def pathFits {d v c w m : Nat} (x : Name) : List (Hop d v c w m) → Bool
  | [] => true
  | h :: tail => canStart x && pathFits (.kid x h.second) tail

/-- At each step Bob assembles the material from the shares and checks the tag with his mask.
Alice checks the returned string. The sender is determined by the public direction of the name.
For the next step the parties carry over the independently computed child masks. If the address
space is insufficient or on a rejection, the result of the whole chain is none. -/
def walk {d v c w m : Nat} (hash : Raw d v c w → BitVec w) (dh : BitVec d → BitVec v)
    (toBob : Name → Bool) (x : Name) (aPad bPad : BitVec w) :
    List (Hop d v c w m) → Option (List (BitVec d))
  | [] => some []
  | h :: tail => do
    guard (canStart x)
    let a := derive h.raw
    let b ← receive hash bPad (Multipath.split h.raw h.masks) (WC.tag hash aPad h.raw)
    guard (a.ack == b.ack)
    let (sender, receiver) := if toBob x then (a.chunk, b.chunk) else (b.chunk, a.chunk)
    let msg ← KeyUse.openPacket dh receiver (KeyUse.sealPacket dh sender h.message)
    let next ← walk hash dh toBob (.kid x h.second)
      (if h.second then a.second else a.first) (if h.second then b.second else b.first) tail
    return msg :: next

/-- On any finite path of honest attempts with a common initial mask and full delivery, the
texts transmitted in both directions are recovered exactly, as long as the names fit. When the
depth is exhausted the function returns a rejection. Network failures, repeated responses and
restarts between the start and the confirmation are not part of this path. -/
theorem honest_path {d v c w m : Nat} (hash : Raw d v c w → BitVec w)
    (dh : BitVec d → BitVec v) (toBob : Name → Bool) (x : Name) (pad : BitVec w)
    (runs : List (Hop d v c w m)) :
    walk hash dh toBob x pad pad runs =
      if pathFits x runs then some (runs.map Hop.message) else none := by
  induction runs generalizing x pad with
  | nil => rfl
  | cons h tail ih =>
    cases cap : canStart x <;> cases dir : toBob x <;>
      simp [walk, pathFits, cap, dir, receive_honest, KeyUse.open_seal, ih, guard]
    all_goals split <;> rfl

end Retry.Pilot

