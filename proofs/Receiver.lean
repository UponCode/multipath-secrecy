import Frames
import Toeplitz

set_option autoImplicit false

/-!
# An executable reference receiver for one assembly window

This module defines a function that Bob's device can run on the bytes it receives, and proves
what it computes. The function `window` takes, for each envelope, the number of the input it
arrived on and its bytes; it opens the envelope, parses the route frame, keeps the first frame
per name and route in a buffer, and at the first full tuple takes Bob's local decision. The bench
runs the instance `pilot3Receiver` of profile `IC-PILOT-3` with `lake env lean --run
pilot/Receiver.lean` on the same envelopes as the Python receiver.

## What is proved

* Format. `parse_encode`: the canonical envelope of a frame parses to that frame.
  `parse_sound`: every envelope that parses as a route frame is the canonical envelope of the
  parsed frame, arrived on the route it names, which is one of the session's `m + 1` routes, has
  a name in `[8, 2^32)` and the session label of 8 bytes. Every other envelope is not a frame
  (`Arrival.unbound`, `other`, `malformed`) and does not change the buffer. `frame_name`: the
  names that parse are those the existing decoder `Pilot.decodeName` accepts, with the same
  number; whether a name can start a round (`Pilot.canStart`, below `2^31`) is a separate
  check, made in the decision. `name_bounds`: the boundary values of the field.
* Bytes. `bigValue_bigBytes`, `bigBytes_bigValue`, `toBytes_ofBytes`, `ofBytes_toBytes`: the
  big-endian reading of `k` bytes as `8k` bits is a bijection. `toBytes_split`, `raw_fields`:
  the fields of the issued material are the byte ranges of the round value of section 5 of the
  specification.
* Assembly. `Represents`: the buffer holds, for every name and route, the first frame content
  among the arrived frames (`Frames.firstOn`). `represents_offer`, `complete_gather`,
  `represents_drop`: offering a frame is appending it, the full tuple the buffer reports is the
  assembled tuple `Frames.gather`, dropping a name is dropping its frames.
* The window. `window_incomplete`: if the inputs end without a full tuple, all of them were
  consumed, Bob's state did not change (no mask spent, nothing counted),
  no tuple is full among the frames that parsed, and the buffer represents them.
  `window_complete`: otherwise the window stopped at the first input after which some tuple is
  full; that input is a frame of the decided name; the tuple is the assembled tuple `gather`;
  the decision and Bob's new state are those of `decideRound` on it; the buffer represents the
  arrived frames without that name. Both hold for every input sequence, with any other names,
  envelopes that do not parse, gaps, repeats, conflicting frames at one place and any order;
  `Frames.gather_perm`, `gather_dup`, `gather_skip` then say which of these change the tuple.
* The decision. `decide_noChildren`, `decide_limit_strict`, `decide_noMask`,
  `decide_limit_loose`: the refusals before the check, and what they change. `decide_check`: when
  the check is reached, the decision is `Pilot.receiveVeiled` with Bob's mask on the value shares
  and the tag shares; a mismatch spends the mask, a match issues the material, answers with the
  name followed by the confirmation string, spends the mask and stores the two child masks.
  `decide_accepted_iff`: the exact condition of acceptance.
* Reachability. `window_honest`, `pilot3_honest`: an honest round of `m + 1` envelopes is
  accepted, at every width and for `IC-PILOT-3` at its real widths.
* The profile. `pilot3Receiver` is `window` with three routes, 1,024-byte blocks, 8-byte tags
  and the Toeplitz round hash `pilot3Hash`; `pilot3_incomplete`, `pilot3_complete` state the
  window theorems for this very function.

## Assumptions and boundaries of the statements

* The input route number is given by the environment, separately from the route byte of the
  envelope; the function compares the two. What the transport delivers on which input is
  outside the function.
* One window: the function stops at the first full tuple. It has no time, no eviction of
  partial tuples and no limit on their number; the bench drops a partial tuple after a while or
  when too many are kept, and that is not covered. The window theorems take any buffer that
  represents earlier frames without a full tuple, so consecutive windows of one queue without
  eviction are covered by applying them in turn.
* Bob's state here is his round masks and his check counter. Data keys are part of the decision
  (`Decision.accepted` carries the material); where the device stores them is outside. Durable
  storage, the order of writes, the anchor and restarts are outside.
* The hash is a parameter of `window`; `pilot3Hash` is `Toeplitz.hash` with the key bits of
  `pilot/Vectors.lean`. That this hash is the one of section 4 of the specification is checked
  by the reference vectors, not by a theorem here.
* Counting follows rule 6 of the specification and the bench: the counter runs with or without
  a limit; strict counting counts a full tuple before the mask is looked up, loose counting only
  a check made with a mask. At the limit the step is refused whole.

## What is not here

* No statement about the game: nothing here says that the frames come from a strategy of the
  game or relates the decision to `Veil.vAcc`, `vTheir` or `vReply`. `Landing.lean` does that
  for an adversary at the level of envelopes, and `Attempt.lean` for the first attempts of a
  session.
* No statement about the Python or JavaScript programs. Their agreement with this function is
  tested on listed inputs (`pilot/test_receiver.py`).
* The Lean compiler, the interpreter that runs `lake env lean --run`, the harness that converts
  hexadecimal test input to bytes, the operating system and the transport are trusted.
-/

namespace Retry
namespace Receiver

open WC (Tape)
open Retry.Pilot (Raw Material derive receiveVeiled lowBytes lowValue)
open Retry.Frames (Frame firstOn gather pairUp)

/-! ## Bytes -/

/-- A byte string, first byte first. -/
abbrev Bytes := List (BitVec 8)

/-- The value of a byte string read big-endian (first byte most significant). -/
def bigValue (bs : Bytes) : Nat := lowValue bs.reverse

/-- The `k`-byte big-endian representation of `n` (the low `8k` bits). -/
def bigBytes (k n : Nat) : Bytes := (lowBytes k n).reverse

/-- A byte string read as a bit vector of `n` bits, big-endian. -/
def ofBytes (n : Nat) (bs : Bytes) : BitVec n := BitVec.ofNat n (bigValue bs)

/-- The `k`-byte big-endian representation of a bit vector. -/
def toBytes {n : Nat} (k : Nat) (x : BitVec n) : Bytes := bigBytes k x.toNat

/-! ## Widths of the profile family -/

/-- Bytes of a round value: the data key (`dB + wB`), the confirmation string (`wB`) and two child
masks (`wB` each). -/
def rawLen (dB wB : Nat) : Nat := dB + 4 * wB

/-- Bytes of a route frame: name (4), value share, tag share. -/
def frameLen (dB wB : Nat) : Nat := 4 + rawLen dB wB + wB

/-- The round value of the profile with a data block of `dB` bytes and tags, confirmation strings
and masks of `wB` bytes. -/
abbrev RawB (dB wB : Nat) := Raw (8 * dB) (8 * wB) (8 * wB) (8 * wB)

/-- The content of a route frame: a share of the round value and a share of the tag. -/
abbrev Body (dB wB : Nat) := RawB dB wB × BitVec (8 * wB)

/-! ## Envelopes and route frames -/

/-- What one envelope at Bob's input is for the round assembler. -/
inductive Arrival (X : Type) where
  /-- Shorter than an envelope, another session label, or another input than the route it
  names, or a route outside the session. -/
  | unbound
  /-- An envelope of the session of another kind than a route frame of a round. -/
  | other
  /-- A route frame of the wrong length or under a reserved name (below 8). -/
  | malformed
  /-- A well-formed route frame. -/
  | frame (f : Frame X)

/-- The frame carried by an arrival, if any. -/
def Arrival.frame? {X : Type} : Arrival X → Option (Frame X)
  | .frame f => some f
  | _ => none

/-- Kind byte of a route frame of a round. -/
def kindShare : BitVec 8 := 1

/-- Parse a route frame that arrived on input `route`. -/
def parseFrame (dB wB : Nat) (route : Nat) (frame : Bytes) : Arrival (Body dB wB) :=
  if frame.length = frameLen dB wB ∧ 8 ≤ bigValue (frame.take 4) then
    .frame ⟨bigValue (frame.take 4), route,
      (ofBytes _ ((frame.drop 4).take (rawLen dB wB)),
        ofBytes _ (frame.drop (4 + rawLen dB wB)))⟩
  else .malformed

/-- Open one envelope that arrived on input `route` of a session with `m + 1` routes and the label
`label`: kind (1) ‖ label (8) ‖ route number (1) ‖ frame. -/
def parseEnvelope (dB wB m : Nat) (label : Bytes) (input : Nat × Bytes) : Arrival (Body dB wB) :=
  let route := input.1
  let bs := input.2
  if 10 ≤ bs.length ∧ (bs.drop 1).take 8 = label ∧ (bs.getD 9 0).toNat = route ∧ route < m + 1 then
    if bs.headD 0 = kindShare then parseFrame dB wB route (bs.drop 10) else .other
  else .unbound

/-- The canonical bytes of a route frame. -/
def encodeFrame (dB wB : Nat) (f : Frame (Body dB wB)) : Bytes :=
  bigBytes 4 f.name ++ toBytes (rawLen dB wB) f.body.1 ++ toBytes wB f.body.2

/-- The canonical envelope of a route frame. -/
def encodeEnvelope (dB wB : Nat) (label : Bytes) (f : Frame (Body dB wB)) : Bytes :=
  kindShare :: (label ++ (BitVec.ofNat 8 f.route :: encodeFrame dB wB f))

/-- The frames among the inputs, in order of arrival. -/
def parsed (dB wB m : Nat) (label : Bytes) (inputs : List (Nat × Bytes)) :
    List (Frame (Body dB wB)) :=
  inputs.filterMap fun x => (parseEnvelope dB wB m label x).frame?

/-! ## The assembly buffer -/

/-- The slots of one name, one per route: the first frame content seen on that route. -/
abbrev Slots (X : Type) := List (Option X)

/-- Bob's volatile buffer: for each name with at least one frame, its slots. -/
abbrev Buffer (X : Type) := List (Nat × Slots X)

/-- Slot `j` of a slot list. -/
def slotAt {X : Type} : Slots X → Nat → Option X
  | [], _ => none
  | o :: _, 0 => o
  | _ :: s, j + 1 => slotAt s j

/-- Fill slot `j` if it is empty; an occupied slot keeps its first content. -/
def fill {X : Type} : Slots X → Nat → X → Slots X
  | [], _, _ => []
  | none :: s, 0, x => some x :: s
  | some y :: s, 0, _ => some y :: s
  | o :: s, j + 1, x => o :: fill s j x

/-- The slots of name `i`, if the buffer has any. -/
def slotsOf {X : Type} : Buffer X → Nat → Option (Slots X)
  | [], _ => none
  | (k, s) :: rest, i => if k = i then some s else slotsOf rest i

/-- Slot `j` of name `i`. -/
def slot {X : Type} (buf : Buffer X) (i j : Nat) : Option X :=
  match slotsOf buf i with
  | some s => slotAt s j
  | none => none

/-- Put a frame into the buffer of `n` routes: a new name gets `n` empty slots first. -/
def offer {X : Type} (n : Nat) (f : Frame X) : Buffer X → Buffer X
  | [] => [(f.name, fill (List.replicate n none) f.route f.body)]
  | (k, s) :: rest =>
    if k = f.name then (k, fill s f.route f.body) :: rest else (k, s) :: offer n f rest

/-- Drop the slots of name `i`. -/
def drop {X : Type} : Buffer X → Nat → Buffer X
  | [], _ => []
  | (k, s) :: rest, i => if k = i then drop rest i else (k, s) :: drop rest i

/-- The full tuple of a slot list of `n` routes, or none while a slot is empty. -/
def tapeOf {X : Type} : (n : Nat) → Slots X → Option (Tape X n)
  | 0, _ => some .nil
  | _ + 1, [] => none
  | n + 1, o :: s => pairUp o (tapeOf n s)

/-- The full tuple of name `i`, if all its slots are filled. -/
def complete {X : Type} (n : Nat) (buf : Buffer X) (i : Nat) : Option (Tape X n) :=
  match slotsOf buf i with
  | some s => tapeOf n s
  | none => none

/-! ## Bob's local decision on a full tuple -/

/-- The value shares of a tuple of frame contents. -/
def firsts {A B : Type} : {n : Nat} → Tape (A × B) n → Tape A n
  | _, .nil => .nil
  | _, .cons x xs => .cons x.1 (firsts xs)

/-- The tag shares of a tuple of frame contents. -/
def seconds {A B : Type} : {n : Nat} → Tape (A × B) n → Tape B n
  | _, .nil => .nil
  | _, .cons x xs => .cons x.2 (seconds xs)

/-- Settings of the session that the decision reads: the limit on checks (none: no limit) and
whether counting is strict (section 8, rule 6, of the specification). -/
structure Config where
  limit : Option Nat
  strict : Bool

/-- What Bob holds that the decision reads and changes: his round masks by name and the number of
checks counted so far. Data keys are part of the decision's result, not of this state. -/
structure State (wB : Nat) where
  masks : List (Nat × BitVec (8 * wB))
  checks : Nat

/-- The mask under name `i`: the first entry with that name. -/
def maskOf {w : Nat} : List (Nat × BitVec w) → Nat → Option (BitVec w)
  | [], _ => none
  | (k, b) :: rest, i => if k = i then some b else maskOf rest i

/-- Spend the mask under name `i`: remove every entry with that name. -/
def spend {w : Nat} : List (Nat × BitVec w) → Nat → List (Nat × BitVec w)
  | [], _ => []
  | (k, b) :: rest, i => if k = i then spend rest i else (k, b) :: spend rest i

/-- Bob's decision on a full tuple under name `i`. -/
inductive Decision (dB wB : Nat) where
  /-- The name cannot start a round (`2^31 ≤ i`): refused before anything changes. -/
  | noChildren
  /-- The session limit is reached: refused whole, nothing changes. -/
  | limit
  /-- Bob holds no mask for the name: nothing is answered. -/
  | noMask
  /-- The tag does not match: nothing is answered, the mask is spent. -/
  | badTag
  /-- Accepted: the material of the round and the confirmation frame. -/
  | accepted (mat : Material (8 * dB) (8 * wB) (8 * wB) (8 * wB)) (ack : Bytes)

/-- Whether the limit is reached for the next counted check. -/
def atLimit (cfg : Config) (checks : Nat) : Bool :=
  match cfg.limit with
  | some b => decide (b ≤ checks)
  | none => false

/-- The counter after one counted check. The counter runs with or without a limit; a limit only
refuses the check that would reach beyond it. -/
def count (checks : Nat) : Nat := checks + 1

/-- Bob's local decision on the full tuple `t` of name `i`, in the order of section 5.2 and
rule 6 of the specification. -/
def decideRound {dB wB m : Nat} (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (st : State wB) (i : Nat) (t : Tape (Body dB wB) (m + 1)) : Decision dB wB × State wB :=
  if 2 ^ 31 ≤ i then (.noChildren, st)
  else if cfg.strict ∧ atLimit cfg st.checks then (.limit, st)
  else
    let c1 := if cfg.strict then count st.checks else st.checks
    match maskOf st.masks i with
    | none => (.noMask, ⟨st.masks, c1⟩)
    | some pad =>
      if !cfg.strict ∧ atLimit cfg st.checks then (.limit, st)
      else
        let c2 := if cfg.strict then c1 else count st.checks
        let left := spend st.masks i
        match receiveVeiled hash pad (firsts t) (seconds t) with
        | none => (.badTag, ⟨left, c2⟩)
        | some mat =>
          (.accepted mat (bigBytes 4 i ++ toBytes wB mat.ack),
            ⟨(2 * i, mat.first) :: (2 * i + 1, mat.second) :: left, c2⟩)

/-! ## One assembly window -/

/-- The outcome of one window. -/
inductive Outcome (dB wB : Nat) where
  /-- The inputs ended without a full tuple. -/
  | incomplete
  /-- The tuple of name `i` became full; Bob decided. -/
  | complete (i : Nat) (d : Decision dB wB)

/-- The result of one window: the outcome, how many inputs were consumed, the buffer left for the
next window and Bob's state. -/
structure Result (dB wB : Nat) where
  outcome : Outcome dB wB
  used : Nat
  buffer : Buffer (Body dB wB)
  state : State wB

/-- Bob's receiver for one assembly window: open each envelope, put each well-formed route frame
into the buffer (first frame per name and route), and at the first full tuple take the local
decision and stop. The tuple of that name leaves the buffer. -/
def window {dB wB : Nat} (m : Nat) (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (label : Bytes) :
    Buffer (Body dB wB) → State wB → List (Nat × Bytes) → Result dB wB
  | buf, st, [] => ⟨.incomplete, 0, buf, st⟩
  | buf, st, x :: xs =>
    match (parseEnvelope dB wB m label x).frame? with
    | none =>
      let r := window m hash cfg label buf st xs
      { r with used := r.used + 1 }
    | some f =>
      let buf' := offer (m + 1) f buf
      match complete (m + 1) buf' f.name with
      | some t =>
        let ds := decideRound (m := m) hash cfg st f.name t
        ⟨.complete f.name ds.1, 1, drop buf' f.name, ds.2⟩
      | none =>
        let r := window m hash cfg label buf' st xs
        { r with used := r.used + 1 }


/-! ## Byte strings and bit vectors -/

section Bytes

/-- The little-endian representation of `n` has `k` bytes. -/
theorem lowBytes_length (k n : Nat) : (lowBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [lowBytes, ih]

/-- The value of `k` bytes is below `256^k`. -/
theorem lowValue_lt (bs : Bytes) : lowValue bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    simp only [lowValue, List.length_cons, Nat.pow_succ]
    omega

/-- A number below `256^k` is read back from its `k` bytes. -/
theorem lowValue_lowBytes (k n : Nat) (h : n < 256 ^ k) : lowValue (lowBytes k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at h; change 0 = n; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hd : n / 256 < 256 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    simp only [lowBytes, lowValue, BitVec.toNat_ofNat, ih _ hd]
    change n % 256 + 256 * (n / 256) = n
    omega

/-- A byte string is written back from its value. -/
theorem lowBytes_lowValue (bs : Bytes) : lowBytes bs.length (lowValue bs) = bs := by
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

/-- Only the low `k` bytes of a number enter its `k`-byte representation. -/
theorem lowBytes_mod (k n : Nat) : lowBytes k (n % 256 ^ k) = lowBytes k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [lowBytes, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd n ⟨256 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have e : n % 256 ^ (k + 1) / 256 = n / 256 % 256 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
      rw [e, ih]

/-- Splitting a representation: the low `b` bytes, then the next `a` bytes. -/
theorem lowBytes_add (a b n : Nat) :
    lowBytes (b + a) n = lowBytes b n ++ lowBytes a (n / 256 ^ b) := by
  induction b generalizing n with
  | zero => simp [lowBytes]
  | succ b ih =>
    rw [Nat.add_right_comm]
    simp only [lowBytes, List.cons_append, List.cons.injEq, true_and]
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ b)]

/-- `2^(8k) = 256^k`. -/
theorem pow_bytes (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

/-- The big-endian representation of `n` has `k` bytes. -/
theorem bigBytes_length (k n : Nat) : (bigBytes k n).length = k := by
  simp [bigBytes, lowBytes_length]

/-- The value of a byte string is below `2^(8·length)`. -/
theorem bigValue_lt (bs : Bytes) : bigValue bs < 2 ^ (8 * bs.length) := by
  have h := lowValue_lt bs.reverse
  rw [List.length_reverse] at h
  rw [pow_bytes]
  exact h

/-- A number below `2^(8k)` is read back from its `k` big-endian bytes. -/
theorem bigValue_bigBytes (k n : Nat) (h : n < 2 ^ (8 * k)) : bigValue (bigBytes k n) = n := by
  rw [pow_bytes] at h
  simp [bigValue, bigBytes, lowValue_lowBytes k n h]

/-- A byte string is written back from its big-endian value. -/
theorem bigBytes_bigValue (bs : Bytes) : bigBytes bs.length (bigValue bs) = bs := by
  have h := lowBytes_lowValue bs.reverse
  rw [List.length_reverse] at h
  simp [bigBytes, bigValue, h]

/-- `toBytes k` gives `k` bytes. -/
theorem toBytes_length {n : Nat} (k : Nat) (x : BitVec n) : (toBytes k x).length = k :=
  bigBytes_length k x.toNat

/-- Reading `k` bytes as a vector of `8k` bits and writing it back gives the same bytes. -/
theorem toBytes_ofBytes (bs : Bytes) {n : Nat} (hn : n = 8 * bs.length) :
    toBytes bs.length (ofBytes n bs) = bs := by
  unfold toBytes ofBytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by subst hn; exact bigValue_lt bs)]
  exact bigBytes_bigValue bs

/-- The same for a byte string of known length `k`. -/
theorem toBytes_ofBytes_of (bs : Bytes) {k n : Nat} (hk : bs.length = k) (hn : n = 8 * k) :
    toBytes k (ofBytes n bs) = bs := by
  subst hk; exact toBytes_ofBytes bs hn

/-- Writing a vector of `8k` bits as `k` bytes and reading them back gives the same vector. -/
theorem ofBytes_toBytes (k : Nat) {n : Nat} (x : BitVec n) (hn : n = 8 * k) :
    ofBytes n (toBytes k x) = x := by
  unfold toBytes ofBytes
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, bigValue_bigBytes k _ (by subst hn; exact x.isLt)]
  exact Nat.mod_eq_of_lt x.isLt

/-- The bytes of a vector of `8a + 8b` bits are the bytes of its high `8a` bits followed by the
bytes of its low `8b` bits. -/
theorem toBytes_split (a b : Nat) {g w : Nat} (x : BitVec (g + w)) (_hg : g = 8 * a)
    (hw : w = 8 * b) :
    toBytes (a + b) x = toBytes a (KeyGrowth.outOf x) ++ toBytes b (KeyGrowth.padOf x) := by
  have hx : x.toNat < 2 ^ g * 2 ^ w := by rw [← Nat.pow_add]; exact x.isLt
  have e : 2 ^ w = 256 ^ b := by subst hw; exact pow_bytes b
  have hout : (KeyGrowth.outOf x).toNat = x.toNat / 256 ^ b := by
    simp only [KeyGrowth.outOf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)), e]
  have hpad : (KeyGrowth.padOf x).toNat = x.toNat % 256 ^ b := by
    simp only [KeyGrowth.padOf, BitVec.toNat_setWidth]
    rw [e]
  simp only [toBytes, bigBytes, hout, hpad, lowBytes_mod]
  rw [Nat.add_comm a b, lowBytes_add, List.reverse_append]

end Bytes

/-! ## The frame format -/

section Format

variable {dB wB m : Nat}

/-- The bit width of the round value is eight times its byte length. -/
theorem width_raw (dB wB : Nat) :
    ((8 * dB + 8 * wB) + 8 * wB) + (8 * wB + 8 * wB) = 8 * rawLen dB wB := by
  unfold rawLen; omega

/-- Parsing the canonical envelope of a frame gives the frame back, when the label has 8 bytes,
the name is in `[8, 2^32)` and the route is one of the session's `m + 1` routes and fits a byte. -/
theorem parse_encode (label : Bytes) (f : Frame (Body dB wB)) (hl : label.length = 8)
    (lo : 8 ≤ f.name) (hi : f.name < 2 ^ 32) (hr : f.route < m + 1) (hb : f.route < 256) :
    parseEnvelope dB wB m label (f.route, encodeEnvelope dB wB label f) = .frame f := by
  obtain ⟨i, r, b1, b2⟩ := f
  simp only at lo hi hr hb
  have h4 : (bigBytes 4 i).length = 4 := bigBytes_length 4 i
  have hv : bigValue (bigBytes 4 i) = i := bigValue_bigBytes 4 i hi
  have l1 : (toBytes (rawLen dB wB) b1).length = rawLen dB wB := toBytes_length _ b1
  have l2 : (toBytes wB b2).length = wB := toBytes_length _ b2
  have e1 : ofBytes (((8 * dB + 8 * wB) + 8 * wB) + (8 * wB + 8 * wB))
      (toBytes (rawLen dB wB) b1) = b1 := ofBytes_toBytes _ b1 (width_raw dB wB)
  have e2 : ofBytes (8 * wB) (toBytes wB b2) = b2 := ofBytes_toBytes _ b2 rfl
  have hroute : (BitVec.ofNat 8 r).toNat = r := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  unfold parseEnvelope encodeEnvelope encodeFrame parseFrame frameLen
  simp only [List.length_cons, List.length_append, h4, l1, l2, hl, List.drop_succ_cons,
    List.drop_zero, List.headD_cons, List.getD_eq_getElem?_getD]
  have t8 : (label ++ BitVec.ofNat 8 r :: (bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++
      toBytes wB b2)).take 8 = label := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have g9 : (kindShare :: (label ++ BitVec.ofNat 8 r :: (bigBytes 4 i ++
      toBytes (rawLen dB wB) b1 ++ toBytes wB b2)))[9]? = some (BitVec.ofNat 8 r) := by
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega), hl]
    rfl
  have d8 : (label ++ BitVec.ofNat 8 r :: (bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++
      toBytes wB b2)).drop 9 = bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++ toBytes wB b2 := by
    rw [List.drop_append, List.drop_of_length_le (by omega), hl]
    simp
  rw [t8, g9]
  simp only [Option.getD_some, hroute, d8]
  have tk : (bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++ toBytes wB b2).take 4 =
      bigBytes 4 i := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have dk : (bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++ toBytes wB b2).drop 4 =
      toBytes (rawLen dB wB) b1 ++ toBytes wB b2 := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega)]
    simp
  have dk2 : (bigBytes 4 i ++ toBytes (rawLen dB wB) b1 ++ toBytes wB b2).drop
      (4 + rawLen dB wB) = toBytes wB b2 := by
    rw [List.drop_append_of_le_length (by simp [h4, l1])] <;> simp [h4, l1]
  have tk2 : (toBytes (rawLen dB wB) b1 ++ toBytes wB b2).take (rawLen dB wB) =
      toBytes (rawLen dB wB) b1 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [tk, dk, dk2, tk2, hv, e1, e2]
  have c1 : 9 ≤ 8 + (4 + rawLen dB wB + wB + 1) := by omega
  have c2 : (bigBytes 4 i).length + ((toBytes (rawLen dB wB) b1).length +
      (toBytes wB b2).length) = 4 + rawLen dB wB + wB := by rw [h4, l1, l2]; omega
  simp [hr, lo, c1, c2]

end Format

section Sound

variable {dB wB m : Nat}

/-- A frame is cut into its name, its value share and its tag share and put back together. -/
theorem frame_pieces (fr : Bytes) (k : Nat) :
    fr = fr.take 4 ++ (fr.drop 4).take k ++ fr.drop (4 + k) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- Every envelope that parses as a route frame is the canonical envelope of that frame. Its
input route is the frame's route and one of the session's `m + 1` routes, its name is in
`[8, 2^32)`, and the session label has 8 bytes. -/
theorem parse_sound (label : Bytes) (r : Nat) (bs : Bytes) (f : Frame (Body dB wB))
    (h : parseEnvelope dB wB m label (r, bs) = .frame f) :
    bs = encodeEnvelope dB wB label f ∧ f.route = r ∧ r < m + 1 ∧ 8 ≤ f.name ∧
      f.name < 2 ^ 32 ∧ label.length = 8 := by
  unfold parseEnvelope at h
  simp only at h
  split at h
  next c =>
    obtain ⟨len, lab, rt, hr⟩ := c
    split at h
    next hk =>
      unfold parseFrame at h
      split at h
      next fc =>
        obtain ⟨flen, lo⟩ := fc
        cases h
        obtain ⟨b0, rest, hbs⟩ : ∃ b0 rest, bs = b0 :: rest := by
          cases bs with
          | nil => simp at len
          | cons b0 rest => exact ⟨b0, rest, rfl⟩
        subst hbs
        simp only [List.length_cons, List.drop_succ_cons, List.drop_zero, List.headD_cons]
          at len lab hk flen lo ⊢
        have rl : 9 ≤ rest.length := by omega
        have ll : label.length = 8 := by rw [← lab, List.length_take]; omega
        have g8 : (b0 :: rest).getD 9 0 = rest[8] := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show 8 < rest.length by omega)]
        rw [g8] at rt
        have e8 : rest[8] = BitVec.ofNat 8 r := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, ← rt]
          exact (Nat.mod_eq_of_lt rest[8].isLt).symm
        have hd : rest.drop 8 = rest[8] :: rest.drop 9 :=
          List.drop_eq_getElem_cons (by omega)
        have l4 : ((rest.drop 9).take 4).length = 4 := by
          simp only [List.length_take, flen, frameLen]; omega
        have lv : bigValue ((rest.drop 9).take 4) < 2 ^ 32 := by
          have := bigValue_lt ((rest.drop 9).take 4); rw [l4] at this; exact this
        have ls : (((rest.drop 9).drop 4).take (rawLen dB wB)).length = rawLen dB wB := by
          simp only [List.length_take, List.length_drop, flen, frameLen]; omega
        have lt : ((rest.drop 9).drop (4 + rawLen dB wB)).length = wB := by
          simp only [List.length_drop, flen, frameLen]; omega
        refine ⟨?_, by simp, hr, lo, lv, ll⟩
        have t1 := toBytes_ofBytes_of _ ls (width_raw dB wB)
        have t2 := toBytes_ofBytes_of ((rest.drop 9).drop (4 + rawLen dB wB)) lt rfl
        have t3 : bigBytes 4 (bigValue ((rest.drop 9).take 4)) = (rest.drop 9).take 4 := by
          have := bigBytes_bigValue ((rest.drop 9).take 4); rwa [l4] at this
        rw [hk]
        unfold encodeEnvelope encodeFrame
        simp only
        rw [t1, t2, t3, ← frame_pieces (rest.drop 9) (rawLen dB wB), ← e8, ← hd, ← lab,
          List.take_append_drop]
      next => simp at h
    next => simp at h
  next => simp at h

/-- The names of frames that parse are exactly the names the existing decoder accepts; a name
can start a round (`Pilot.canStart`) exactly when it is below `2^31`. The format check and the
check for encodable children are separate: the parser accepts every name in `[8, 2^32)`. -/
theorem frame_name (n : Nat) (lo : 8 ≤ n) (hi : n < 2 ^ 32) :
    Pilot.decodeName (bigBytes 4 n) = some (Pilot.nameAt n) ∧ Pilot.rank (Pilot.nameAt n) = n ∧
      Pilot.canStart (Pilot.nameAt n) = decide (n < 2 ^ 31) := by
  have spec := Pilot.nameAt_spec n lo
  have hl : (bigBytes 4 n).length = 4 := bigBytes_length 4 n
  have hv : bigValue (bigBytes 4 n) = n := bigValue_bigBytes 4 n hi
  refine ⟨?_, spec.2, ?_⟩
  · unfold Pilot.decodeName
    simp only [hl]
    have hv' : lowValue (bigBytes 4 n).reverse = n := hv
    simp [hv', lo]
  · simp [Pilot.canStart, spec.1, spec.2]

/-- The boundaries of the name field: 7 is reserved, 8 and 15 are the first and last roots, 16
is the first child, `2^31 - 1` is the last name that can start a round, `2^31` and `2^32 - 1`
are well-formed names that cannot. -/
theorem name_bounds :
    bigValue [0, 0, 0, 7] = 7 ∧ bigValue [0, 0, 0, 8] = 8 ∧ bigValue [0, 0, 0, 15] = 15 ∧
      bigValue [0, 0, 0, 16] = 16 ∧ bigValue [0x7f, 0xff, 0xff, 0xff] = 2 ^ 31 - 1 ∧
      bigValue [0x80, 0, 0, 0] = 2 ^ 31 ∧ bigValue [0xff, 0xff, 0xff, 0xff] = 2 ^ 32 - 1 := by
  decide

end Sound

/-! ## The buffer and the assembly rule -/

section Assemble

variable {X : Type}

/-- The first frame on a place after one more frame arrived. -/
theorem firstOn_snoc (i j : Nat) (fs : List (Frame X)) (f : Frame X) :
    firstOn i j (fs ++ [f]) =
      (firstOn i j fs).or (if f.name = i ∧ f.route = j then some f.body else none) := by
  induction fs with
  | nil => simp [firstOn]
  | cons g fs ih =>
    show (if g.name = i ∧ g.route = j then some g.body else firstOn i j (fs ++ [f])) =
      (if g.name = i ∧ g.route = j then some g.body else firstOn i j fs).or _
    by_cases e : g.name = i ∧ g.route = j
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e, ih]

/-- A place that is taken stays taken by the same frame, whatever arrives later. -/
theorem firstOn_append_some (i j : Nat) (fs more : List (Frame X)) (x : X)
    (h : firstOn i j fs = some x) : firstOn i j (fs ++ more) = some x := by
  induction fs with
  | nil => simp [firstOn] at h
  | cons g fs ih =>
    show (if g.name = i ∧ g.route = j then some g.body else firstOn i j (fs ++ more)) = some x
    have h' : (if g.name = i ∧ g.route = j then some g.body else firstOn i j fs) = some x := h
    by_cases e : g.name = i ∧ g.route = j
    · rw [ite_eq_left e] at h' ⊢; exact h'
    · rw [ite_eq_right e] at h' ⊢; exact ih h'

/-- A full tuple stays the same full tuple, whatever arrives later. -/
theorem gather_append_some (i : Nat) (fs more : List (Frame X)) :
    ∀ (n j : Nat) (t : Tape X n), gather i n j fs = some t → gather i n j (fs ++ more) = some t
  | 0, _, t, h => by cases t; rfl
  | n + 1, j, t, h => by
    show pairUp (firstOn i j (fs ++ more)) (gather i n (j + 1) (fs ++ more)) = some t
    have h' : pairUp (firstOn i j fs) (gather i n (j + 1) fs) = some t := h
    cases h1 : firstOn i j fs with
    | none => rw [h1] at h'; simp [pairUp] at h'
    | some x =>
      cases h2 : gather i n (j + 1) fs with
      | none => rw [h1, h2] at h'; simp [pairUp] at h'
      | some ts =>
        rw [h1, h2] at h'
        rw [firstOn_append_some i j fs more x h1, gather_append_some i fs more n (j + 1) ts h2]
        exact h'

/-- A frame of another name does not change a tuple. -/
theorem gather_snoc_other (i n j : Nat) (fs : List (Frame X)) (f : Frame X) (h : f.name ≠ i) :
    gather i n j (fs ++ [f]) = gather i n j fs := by
  have e := Frames.gather_skip i fs f [] h n j
  simpa using e

/-- Dropping every frame of name `i` empties the places of `i` and keeps the others. -/
theorem firstOn_filter (i j k : Nat) (fs : List (Frame X)) :
    firstOn k j (fs.filter (fun f => f.name != i)) = if k = i then none else firstOn k j fs := by
  induction fs with
  | nil => simp [firstOn]
  | cons g fs ih =>
    by_cases gi : g.name = i
    · have drop : (g :: fs).filter (fun f => f.name != i) = fs.filter (fun f => f.name != i) := by
        simp [gi]
      rw [drop, ih]
      by_cases ki : k = i
      · simp [ki]
      · simp only [ki, ite_false]
        exact (Frames.firstOn_skip k j g fs (fun e => ki (e.1 ▸ gi))).symm
    · have keep : (g :: fs).filter (fun f => f.name != i) =
          g :: fs.filter (fun f => f.name != i) := by simp [gi]
      rw [keep]
      show (if g.name = k ∧ g.route = j then some g.body
          else firstOn k j (fs.filter (fun f => f.name != i))) =
        if k = i then none else (if g.name = k ∧ g.route = j then some g.body else firstOn k j fs)
      rw [ih]
      by_cases ki : k = i
      · simp [ki, gi]
      · simp [ki]

/-- Slot `t` of empty slots is empty. -/
theorem slotAt_replicate (n t : Nat) : slotAt (List.replicate n (none : Option X)) t = none := by
  induction n generalizing t with
  | zero => cases t <;> rfl
  | succ n ih => cases t <;> simp [List.replicate_succ, slotAt, ih]

/-- Filling a slot keeps the number of slots. -/
theorem fill_length (s : Slots X) (j : Nat) (x : X) : (fill s j x).length = s.length := by
  induction s generalizing j with
  | nil => rfl
  | cons o s ih => cases j <;> cases o <;> simp [fill, ih]

/-- Filling slot `j` changes only an empty slot `j`. -/
theorem slotAt_fill (s : Slots X) (j : Nat) (x : X) (hj : j < s.length) (t : Nat) :
    slotAt (fill s j x) t = (slotAt s t).or (if j = t then some x else none) := by
  induction s generalizing j t with
  | nil => simp at hj
  | cons o s ih =>
    cases j with
    | zero => cases o <;> cases t <;> simp [fill, slotAt]
    | succ j =>
      cases t with
      | zero => simp [fill, slotAt]
      | succ t =>
        simp only [fill, slotAt]
        rw [ih j (by simp at hj; omega) t]
        simp

/-- The slots of a name after a frame is offered. -/
theorem slotsOf_offer (n : Nat) (f : Frame X) (buf : Buffer X) (i : Nat) :
    slotsOf (offer n f buf) i = if f.name = i then
      some (fill ((slotsOf buf i).getD (List.replicate n none)) f.route f.body)
    else slotsOf buf i := by
  induction buf with
  | nil => by_cases e : f.name = i <;> simp [offer, slotsOf, e]
  | cons e rest ih =>
    obtain ⟨k, s⟩ := e
    by_cases kf : k = f.name
    · by_cases fi : f.name = i
      · simp [offer, slotsOf, kf, fi]
      · simp [offer, slotsOf, kf, fi]
    · by_cases ki : k = i
      · have fi : f.name ≠ i := fun h => kf (ki.trans h.symm)
        subst ki
        simp [offer, slotsOf, kf, fi]
      · simp only [offer, kf, ite_false, slotsOf, ki]
        exact ih

/-- The slots of a name after a name is dropped. -/
theorem slotsOf_drop (buf : Buffer X) (i k : Nat) :
    slotsOf (drop buf i) k = if k = i then none else slotsOf buf k := by
  induction buf with
  | nil => simp [drop, slotsOf]
  | cons e rest ih =>
    obtain ⟨j, s⟩ := e
    by_cases ji : j = i
    · simp only [drop, ji, ite_true]
      rw [ih]
      by_cases ki : k = i
      · simp [ki]
      · have kj : ¬ (i = k) := fun h => ki h.symm
        simp [slotsOf, ki, kj]
    · simp only [drop, ji, ite_false, slotsOf]
      rw [ih]
      by_cases jk : j = k
      · have ki : ¬ (k = i) := fun h => ji (jk.trans h)
        simp [jk, ki]
      · simp [jk]

/-- The buffer holds, for every name and every route below `n`, the first frame content that
arrived at that place among the frames `fs`, and every name it holds has `n` slots. -/
def Represents (n : Nat) (buf : Buffer X) (fs : List (Frame X)) : Prop :=
  (∀ i j, j < n → slot buf i j = firstOn i j fs) ∧ (∀ i s, slotsOf buf i = some s → s.length = n)

/-- No name has a full tuple of `n` routes among the frames `fs`. -/
def NoneFull (n : Nat) (fs : List (Frame X)) : Prop := ∀ i, gather i n 0 fs = none

/-- The empty buffer represents no frames. -/
theorem represents_nil (n : Nat) : Represents n ([] : Buffer X) [] :=
  ⟨fun _ _ _ => rfl, fun _ _ h => by simp [slotsOf] at h⟩

/-- Among no frames no tuple of at least one route is full. -/
theorem nonefull_nil (n : Nat) (hn : 0 < n) : NoneFull n ([] : List (Frame X)) := by
  intro i
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-- Offering a frame to the buffer is the same as appending it to the arrived frames. -/
theorem represents_offer {n : Nat} {buf : Buffer X} {fs : List (Frame X)} (f : Frame X)
    (rep : Represents n buf fs) (hr : f.route < n) :
    Represents n (offer n f buf) (fs ++ [f]) := by
  have base : ((slotsOf buf f.name).getD (List.replicate n none)).length = n := by
    cases h : slotsOf buf f.name with
    | none => simp
    | some s => exact rep.2 _ _ h
  have baseAt : ∀ j, slotAt ((slotsOf buf f.name).getD (List.replicate n none)) j =
      slot buf f.name j := by
    intro j
    unfold slot
    cases h : slotsOf buf f.name with
    | none => simp [slotAt_replicate]
    | some s => rfl
  refine ⟨fun i j hj => ?_, fun i s h => ?_⟩
  · rw [firstOn_snoc]
    unfold slot
    rw [slotsOf_offer]
    by_cases fi : f.name = i
    · subst fi
      simp only [ite_true]
      rw [slotAt_fill _ _ _ (by rw [base]; exact hr), baseAt, rep.1 _ _ hj]
      simp
    · simp only [fi, ite_false, false_and, Option.or_none]
      exact rep.1 i j hj
  · rw [slotsOf_offer] at h
    by_cases fi : f.name = i
    · simp only [fi, ite_true, Option.some.injEq] at h
      subst h
      rw [fill_length]
      subst fi
      exact base
    · simp only [fi, ite_false] at h
      exact rep.2 i s h

/-- The full tuple of a slot list that agrees with `firstOn` is the assembled tuple. -/
theorem tapeOf_gather (i : Nat) (fs : List (Frame X)) :
    ∀ (n j : Nat) (s : Slots X), s.length = n →
      (∀ t, t < n → slotAt s t = firstOn i (j + t) fs) → tapeOf n s = gather i n j fs
  | 0, _, _, _, _ => rfl
  | n + 1, j, s, hl, hs => by
    cases s with
    | nil => simp at hl
    | cons o s =>
      show pairUp o (tapeOf n s) = pairUp (firstOn i j fs) (gather i n (j + 1) fs)
      have h0 : o = firstOn i j fs := hs 0 (by omega)
      rw [h0, tapeOf_gather i fs n (j + 1) s (by simp at hl; omega) (fun t ht => by
        have e := hs (t + 1) (by omega)
        simp only [slotAt] at e
        rw [e, Nat.add_right_comm, Nat.add_assoc])]

/-- The full tuple the buffer reports for a name is the assembled tuple `gather` of the arrived
frames. -/
theorem complete_gather {n : Nat} {buf : Buffer X} {fs : List (Frame X)}
    (rep : Represents n buf fs) (hn : 0 < n) (i : Nat) :
    complete n buf i = gather i n 0 fs := by
  unfold complete
  cases h : slotsOf buf i with
  | some s =>
    exact tapeOf_gather i fs n 0 s (rep.2 i s h) (fun t ht => by
      have e := rep.1 i t ht
      unfold slot at e
      rw [h] at e
      rw [Nat.zero_add]
      exact e)
  | none =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e := rep.1 i 0 (by omega)
    unfold slot at e
    rw [h] at e
    show none = pairUp (firstOn i 0 fs) (gather i k 1 fs)
    rw [← e]
    rfl

/-- Dropping a name from the buffer is the same as dropping its frames. -/
theorem represents_drop {n : Nat} {buf : Buffer X} {fs : List (Frame X)}
    (rep : Represents n buf fs) (i : Nat) :
    Represents n (drop buf i) (fs.filter (fun f => f.name != i)) := by
  refine ⟨fun k j hj => ?_, fun k s h => ?_⟩
  · rw [firstOn_filter]
    unfold slot
    rw [slotsOf_drop]
    by_cases ki : k = i
    · simp [ki]
    · simp only [ki, ite_false]
      exact rep.1 k j hj
  · rw [slotsOf_drop] at h
    by_cases ki : k = i
    · simp [ki] at h
    · simp only [ki, ite_false] at h
      exact rep.2 k s h

/-- After the tuple of the last frame's name became full and was taken out, no tuple is full. -/
theorem nonefull_drop {n : Nat} {fs : List (Frame X)} (f : Frame X) (nf : NoneFull n fs)
    (hn : 0 < n) : NoneFull n ((fs ++ [f]).filter (fun g => g.name != f.name)) := by
  intro k
  by_cases kf : k = f.name
  · obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    show pairUp (firstOn k 0 _) _ = none
    rw [firstOn_filter, ite_eq_left kf]
    rfl
  · rw [Frames.gather_congr k _ (fs ++ [f]) n 0
        (fun t _ => by rw [firstOn_filter, ite_eq_right kf]),
      gather_snoc_other k n 0 fs f (fun e => kf e.symm)]
    exact nf k

end Assemble

/-! ## One window against the assembly rule -/

section Window

variable {dB wB : Nat} (m : Nat) (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
  (label : Bytes)

/-- An arrival carries a frame exactly when it is that frame. -/
theorem frame?_eq_some {X : Type} (a : Arrival X) (f : Frame X) :
    a.frame? = some f ↔ a = .frame f := by
  cases a <;> simp [Arrival.frame?]

/-- A frame that parses came in on one of the session's routes. -/
theorem parse_route {x : Nat × Bytes} {f : Frame (Body dB wB)}
    (h : (parseEnvelope dB wB m label x).frame? = some f) : f.route < m + 1 := by
  obtain ⟨r, bs⟩ := x
  have s := parse_sound label r bs f ((frame?_eq_some _ _).mp h)
  omega

/-- An envelope that does not parse adds no frame. -/
theorem parsed_cons_none {x : Nat × Bytes} (xs : List (Nat × Bytes))
    (h : (parseEnvelope dB wB m label x).frame? = none) :
    parsed dB wB m label (x :: xs) = parsed dB wB m label xs := by
  simp [parsed, h]

/-- An envelope that parses adds its frame. -/
theorem parsed_cons_some {x : Nat × Bytes} (xs : List (Nat × Bytes)) {f : Frame (Body dB wB)}
    (h : (parseEnvelope dB wB m label x).frame? = some f) :
    parsed dB wB m label (x :: xs) = f :: parsed dB wB m label xs := by
  simp [parsed, h]

variable {m hash cfg label}

/-- The window on an envelope that does not parse: the rest of the window, one more input
consumed. -/
theorem window_skip {buf : Buffer (Body dB wB)} {st : State wB} {x : Nat × Bytes}
    (xs : List (Nat × Bytes)) (h : (parseEnvelope dB wB m label x).frame? = none) :
    window m hash cfg label buf st (x :: xs) =
      { window m hash cfg label buf st xs with
        used := (window m hash cfg label buf st xs).used + 1 } := by
  simp only [window, h]

/-- The window on a frame that makes the tuple of its name full: Bob decides and the window
stops. -/
theorem window_full {buf : Buffer (Body dB wB)} {st : State wB} {x : Nat × Bytes}
    (xs : List (Nat × Bytes)) {f : Frame (Body dB wB)} {t : Tape (Body dB wB) (m + 1)}
    (h : (parseEnvelope dB wB m label x).frame? = some f)
    (hc : complete (m + 1) (offer (m + 1) f buf) f.name = some t) :
    window m hash cfg label buf st (x :: xs) =
      ⟨.complete f.name (decideRound (m := m) hash cfg st f.name t).1, 1,
        drop (offer (m + 1) f buf) f.name, (decideRound (m := m) hash cfg st f.name t).2⟩ := by
  simp only [window, h, hc]

/-- The window on a frame that leaves the tuple of its name not full: the rest of the window
with the new buffer. -/
theorem window_more {buf : Buffer (Body dB wB)} {st : State wB} {x : Nat × Bytes}
    (xs : List (Nat × Bytes)) {f : Frame (Body dB wB)}
    (h : (parseEnvelope dB wB m label x).frame? = some f)
    (hc : complete (m + 1) (offer (m + 1) f buf) f.name = none) :
    window m hash cfg label buf st (x :: xs) =
      { window m hash cfg label (offer (m + 1) f buf) st xs with
        used := (window m hash cfg label (offer (m + 1) f buf) st xs).used + 1 } := by
  simp only [window, h, hc]

/-- A frame that does not make its own tuple full makes no tuple full. -/
theorem nonefull_snoc {fs : List (Frame (Body dB wB))} {buf : Buffer (Body dB wB)}
    {f : Frame (Body dB wB)} (nf : NoneFull (m + 1) fs)
    (rep : Represents (m + 1) (offer (m + 1) f buf) (fs ++ [f]))
    (hc : complete (m + 1) (offer (m + 1) f buf) f.name = none) :
    NoneFull (m + 1) (fs ++ [f]) := by
  intro k
  by_cases kf : f.name = k
  · rw [← kf, ← complete_gather rep (Nat.succ_pos m), hc]
  · rw [gather_snoc_other k _ 0 fs f kf]; exact nf k

/-- **The window without a full tuple.** If the buffer represents the frames `fs` and none of
their tuples is full, and the window ends without a full tuple, then it consumed every input,
changed nothing in Bob's state (no mask is spent and nothing is counted), no tuple is full among `fs` followed by the frames that parsed, and the buffer it
leaves represents exactly those frames. -/
theorem window_incomplete : ∀ (inputs : List (Nat × Bytes)) (buf : Buffer (Body dB wB))
    (st : State wB) (fs : List (Frame (Body dB wB))) (r : Result dB wB),
    Represents (m + 1) buf fs → NoneFull (m + 1) fs →
    window m hash cfg label buf st inputs = r → r.outcome = .incomplete →
    r.used = inputs.length ∧ r.state = st ∧
      Represents (m + 1) r.buffer (fs ++ parsed dB wB m label inputs) ∧
      NoneFull (m + 1) (fs ++ parsed dB wB m label inputs)
  | [], buf, st, fs, r, rep, nf, hr, _ => by
    subst hr
    simp only [window, parsed, List.filterMap_nil, List.append_nil, List.length_nil]
    exact ⟨by trivial, by trivial, rep, nf⟩
  | x :: xs, buf, st, fs, r, rep, nf, hr, h => by
    cases hp : (parseEnvelope dB wB m label x).frame? with
    | none =>
      rw [window_skip xs hp] at hr
      subst hr
      have ih := window_incomplete xs buf st fs _ rep nf rfl h
      rw [parsed_cons_none m label xs hp]
      exact ⟨by simp [ih.1], ih.2.1, ih.2.2.1, ih.2.2.2⟩
    | some f =>
      have rep' := represents_offer f rep (parse_route m label hp)
      cases hc : complete (m + 1) (offer (m + 1) f buf) f.name with
      | some t =>
        rw [window_full xs hp hc] at hr
        subst hr
        simp at h
      | none =>
        rw [window_more xs hp hc] at hr
        subst hr
        have ih := window_incomplete xs _ st (fs ++ [f]) _ rep' (nonefull_snoc nf rep' hc) rfl h
        rw [parsed_cons_some m label xs hp, show fs ++ f :: parsed dB wB m label xs =
          fs ++ [f] ++ parsed dB wB m label xs by simp]
        exact ⟨by simp [ih.1], ih.2.1, ih.2.2.1, ih.2.2.2⟩

/-- **The window with a full tuple.** If the buffer represents the frames `fs`, none of their
tuples is full, and the window ends with the tuple of name `i` full and Bob's decision `d`, then:
the window consumed `r.used ≥ 1` inputs; among `fs` followed by the frames of the first
`r.used - 1` inputs no tuple is full; input number `r.used` parses to a frame of name `i`; with
it the tuple of `i` is full and equal to the assembled tuple `gather`; Bob's decision and his
new state are those of `decideRound` on that tuple; the buffer left represents the arrived
frames without the frames of name `i`, and none of their tuples is full. -/
theorem window_complete : ∀ (inputs : List (Nat × Bytes)) (buf : Buffer (Body dB wB))
    (st : State wB) (fs : List (Frame (Body dB wB))) (r : Result dB wB) (i : Nat)
    (d : Decision dB wB),
    Represents (m + 1) buf fs → NoneFull (m + 1) fs →
    window m hash cfg label buf st inputs = r → r.outcome = .complete i d →
    0 < r.used ∧ r.used ≤ inputs.length ∧
      NoneFull (m + 1) (fs ++ parsed dB wB m label (inputs.take (r.used - 1))) ∧
      (∃ x f, inputs[r.used - 1]? = some x ∧ (parseEnvelope dB wB m label x).frame? = some f ∧
        f.name = i) ∧
      ∃ t, gather i (m + 1) 0 (fs ++ parsed dB wB m label (inputs.take r.used)) = some t ∧
        decideRound (m := m) hash cfg st i t = (d, r.state) ∧
        Represents (m + 1) r.buffer
          ((fs ++ parsed dB wB m label (inputs.take r.used)).filter (fun f => f.name != i)) ∧
        NoneFull (m + 1)
          ((fs ++ parsed dB wB m label (inputs.take r.used)).filter (fun f => f.name != i))
  | [], buf, st, fs, r, i, d, _, _, hr, h => by
    subst hr
    simp [window] at h
  | x :: xs, buf, st, fs, r, i, d, rep, nf, hr, h => by
    cases hp : (parseEnvelope dB wB m label x).frame? with
    | none =>
      rw [window_skip xs hp] at hr
      subst hr
      obtain ⟨pos, le, nf1, ⟨y, g, hy, hg, gi⟩, t, ht, hd, hb, hn⟩ :=
        window_complete xs buf st fs _ i d rep nf rfl h
      generalize hu : (window m hash cfg label buf st xs).used = u at *
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at nf1 hy ⊢
      refine ⟨by omega, by simp; omega, ?_, ⟨y, g, by simpa using hy, hg, gi⟩, t, ?_, hd, ?_, ?_⟩
      · rw [List.take_succ_cons, parsed_cons_none m label _ hp]
        exact nf1
      · rw [List.take_succ_cons, parsed_cons_none m label _ hp]; exact ht
      · rw [List.take_succ_cons, parsed_cons_none m label _ hp]; exact hb
      · rw [List.take_succ_cons, parsed_cons_none m label _ hp]; exact hn
    | some f =>
      have rep' := represents_offer f rep (parse_route m label hp)
      cases hc : complete (m + 1) (offer (m + 1) f buf) f.name with
      | some t =>
        rw [window_full xs hp hc] at hr
        subst hr
        simp only [Outcome.complete.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have one : parsed dB wB m label ((x :: xs).take 1) = [f] := by
          rw [List.take_succ_cons, List.take_zero, parsed_cons_some m label [] hp]; rfl
        refine ⟨Nat.one_pos, by simp, ?_, ⟨x, f, rfl, hp, rfl⟩, t, ?_, rfl, ?_, ?_⟩
        · simpa [parsed] using nf
        · rw [one, ← complete_gather rep' (Nat.succ_pos m)]; exact hc
        · rw [one]; exact represents_drop rep' f.name
        · rw [one]; exact nonefull_drop f nf (Nat.succ_pos m)
      | none =>
        rw [window_more xs hp hc] at hr
        subst hr
        obtain ⟨pos, le, nf1, ⟨y, g, hy, hg, gi⟩, t, ht, hd, hb, hn⟩ :=
          window_complete xs _ st (fs ++ [f]) _ i d rep' (nonefull_snoc nf rep' hc) rfl h
        generalize hu : (window m hash cfg label (offer (m + 1) f buf) st xs).used = u at *
        obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at nf1 hy ⊢
        have shift : ∀ k, fs ++ parsed dB wB m label ((x :: xs).take (k + 1)) =
            fs ++ [f] ++ parsed dB wB m label (xs.take k) := by
          intro k
          rw [List.take_succ_cons, parsed_cons_some m label _ hp]
          simp
        refine ⟨by omega, by simp; omega, ?_, ⟨y, g, by simpa using hy, hg, gi⟩, t, ?_, hd, ?_, ?_⟩
        · rw [shift]; exact nf1
        · rw [shift]; exact ht
        · rw [shift]; exact hb
        · rw [shift]; exact hn

end Window

/-! ## Bob's decision against `receiveVeiled` -/

section Decide

variable {dB wB m : Nat} (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config) (st : State wB)
  (i : Nat) (t : Tape (Body dB wB) (m + 1))

/-- A name from `2^31` cannot start a round: the decision is a refusal and nothing changes. -/
theorem decide_noChildren (h : 2 ^ 31 ≤ i) :
    decideRound (m := m) hash cfg st i t = (.noChildren, st) := by
  simp [decideRound, h]

/-- With strict counting the limit is checked first: at the limit the step is refused whole. -/
theorem decide_limit_strict (hi : i < 2 ^ 31) (hs : cfg.strict = true)
    (hl : atLimit cfg st.checks = true) :
    decideRound (m := m) hash cfg st i t = (.limit, st) := by
  simp [decideRound, Nat.not_le.mpr hi, hs, hl]

/-- Without a mask for the name nothing is answered and no mask changes; strict counting still
counts the check. -/
theorem decide_noMask (hi : i < 2 ^ 31) (hs : ¬ (cfg.strict = true ∧ atLimit cfg st.checks = true))
    (hp : maskOf st.masks i = none) :
    decideRound (m := m) hash cfg st i t =
      (.noMask, ⟨st.masks, if cfg.strict then count st.checks else st.checks⟩) := by
  unfold decideRound
  rw [ite_eq_right (Nat.not_le.mpr hi), ite_eq_right hs, hp]

/-- With loose counting the limit is checked only after the mask is found; at the limit the
step is refused whole and the mask stays. -/
theorem decide_limit_loose (hi : i < 2 ^ 31) (hs : cfg.strict = false)
    (hl : atLimit cfg st.checks = true) (pad : BitVec (8 * wB))
    (hp : maskOf st.masks i = some pad) :
    decideRound (m := m) hash cfg st i t = (.limit, st) := by
  simp [decideRound, Nat.not_le.mpr hi, hs, hl, hp]

/-- **The check.** If the name can start a round, the limit is not reached and Bob holds the mask
`pad`, then the decision is exactly `receiveVeiled` with that mask on the value shares and the tag
shares of the tuple: on a mismatch the mask is spent and nothing is issued; on a match Bob issues
the material of `receiveVeiled`, answers with the confirmation frame `name ‖ ack`, spends the
mask and holds the two child masks under `2i` and `2i + 1`. The check is counted once. -/
theorem decide_check (hi : i < 2 ^ 31) (hl : atLimit cfg st.checks = false) (pad : BitVec (8 * wB))
    (hp : maskOf st.masks i = some pad) :
    decideRound (m := m) hash cfg st i t =
      match receiveVeiled hash pad (firsts t) (seconds t) with
      | none => (.badTag, ⟨spend st.masks i, count st.checks⟩)
      | some mat => (.accepted mat (bigBytes 4 i ++ toBytes wB mat.ack),
          ⟨(2 * i, mat.first) :: (2 * i + 1, mat.second) :: spend st.masks i,
            count st.checks⟩) := by
  cases hs : cfg.strict <;>
    simp [decideRound, Nat.not_le.mpr hi, hs, hl, hp] <;>
    split <;> rfl

/-- Bob accepts and issues `mat` exactly when the name can start a round, the limit is not
reached, he holds a mask for the name and `receiveVeiled` with that mask gives `mat`; the answer
is then the name followed by `mat.ack`. -/
theorem decide_accepted_iff (mat : Material (8 * dB) (8 * wB) (8 * wB) (8 * wB)) (ack : Bytes) :
    (decideRound (m := m) hash cfg st i t).1 = .accepted mat ack ↔
      i < 2 ^ 31 ∧ atLimit cfg st.checks = false ∧
        ∃ pad, maskOf st.masks i = some pad ∧
          receiveVeiled hash pad (firsts t) (seconds t) = some mat ∧
          ack = bigBytes 4 i ++ toBytes wB mat.ack := by
  by_cases hi : i < 2 ^ 31
  · cases hl : atLimit cfg st.checks
    · cases hp : maskOf st.masks i with
      | none =>
        rw [decide_noMask hash cfg st i t hi (by simp [hl]) hp]
        simp
      | some pad =>
        rw [decide_check hash cfg st i t hi hl pad hp]
        cases hv : receiveVeiled hash pad (firsts t) (seconds t) with
        | none => simp [hv]
        | some mat' =>
          simp only [hv, Decision.accepted.injEq, hi, true_and, Option.some.injEq,
            exists_eq_left']
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · cases hs : cfg.strict
      · cases hp : maskOf st.masks i with
        | none =>
          rw [decide_noMask hash cfg st i t hi (by simp [hs]) hp]
          simp
        | some pad =>
          rw [decide_limit_loose hash cfg st i t hi hs hl pad hp]
          simp
      · rw [decide_limit_strict hash cfg st i t hi hs hl]
        simp
  · rw [decide_noChildren hash cfg st i t (by omega)]
    simp [hi]

end Decide

/-! ## Fields of the issued material -/

/-- The bytes of a round value are the bytes of the data key (`dB + wB`), of the confirmation
string (`wB`) and of the two child masks (`wB` each), in this order: the fields of `derive` are
the byte ranges `0 … dB+wB-1`, then the next `wB` bytes, and so on, as in section 5 of the
specification. -/
theorem raw_fields {dB wB : Nat} (raw : RawB dB wB) :
    toBytes (rawLen dB wB) raw =
      toBytes (dB + wB) (derive raw).chunk ++ toBytes wB (derive raw).ack ++
        toBytes wB (derive raw).first ++ toBytes wB (derive raw).second := by
  have e : rawLen dB wB = ((dB + wB) + wB) + (wB + wB) := by unfold rawLen; omega
  rw [e, toBytes_split ((dB + wB) + wB) (wB + wB) raw (by omega) (by omega),
    toBytes_split (dB + wB) wB (KeyGrowth.outOf raw) (by omega) rfl,
    toBytes_split wB wB (KeyGrowth.padOf raw) rfl rfl]
  simp [derive, Retry.Data.chunkOf, Retry.Data.confOf, Retry.maskOne, Retry.maskTwo]

/-! ## An honest round is accepted -/

section Honest

/-- Pair the value shares with the tag shares, route by route. -/
def zipT {A B : Type} : {n : Nat} → Tape A n → Tape B n → Tape (A × B) n
  | _, .nil, .nil => .nil
  | _, .cons a as, .cons b bs => .cons (a, b) (zipT as bs)

/-- The value shares of paired shares. -/
theorem firsts_zipT {A B : Type} : ∀ {n : Nat} (as : Tape A n) (bs : Tape B n),
    firsts (zipT as bs) = as
  | _, .nil, .nil => rfl
  | _, .cons a as, .cons b bs => by simp [zipT, firsts, firsts_zipT as bs]

/-- The tag shares of paired shares. -/
theorem seconds_zipT {A B : Type} : ∀ {n : Nat} (as : Tape A n) (bs : Tape B n),
    seconds (zipT as bs) = bs
  | _, .nil, .nil => rfl
  | _, .cons a as, .cons b bs => by simp [zipT, seconds, seconds_zipT as bs]

/-- The envelopes of one round in route order `j, j + 1, …`, each on its own input. -/
def envelopes (dB wB : Nat) (label : Bytes) (i : Nat) :
    {n : Nat} → Nat → Tape (Body dB wB) n → List (Nat × Bytes)
  | _, _, .nil => []
  | _, j, .cons b rest =>
    (j, encodeEnvelope dB wB label ⟨i, j, b⟩) :: envelopes dB wB label i (j + 1) rest

/-- The envelopes of one round, in route order, parse to the frames of that round. -/
theorem parsed_envelopes {dB wB m : Nat} (label : Bytes) (i : Nat) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2 ^ 32) : ∀ {n : Nat} (j : Nat) (tp : Tape (Body dB wB) n),
    j + n ≤ m + 1 → j + n ≤ 256 →
    parsed dB wB m label (envelopes dB wB label i j tp) = Frames.framesOf i j tp
  | _, _, .nil, _, _ => rfl
  | _, j, .cons b rest, h1, h2 => by
    have e := parse_encode (m := m) label ⟨i, j, b⟩ hl lo hi (by simp; omega) (by simp; omega)
    show parsed dB wB m label ((j, encodeEnvelope dB wB label ⟨i, j, b⟩) ::
      envelopes dB wB label i (j + 1) rest) = ⟨i, j, b⟩ :: Frames.framesOf i (j + 1) rest
    rw [parsed_cons_some m label _ (by rw [e]; rfl),
      parsed_envelopes label i hl lo hi (j + 1) rest (by omega) (by omega)]

/-- Every frame parsed from the envelopes of one round has the name of that round. -/
theorem envelopes_name {dB wB m : Nat} (label : Bytes) (i : Nat) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2 ^ 32) : ∀ {n : Nat} (j : Nat) (tp : Tape (Body dB wB) n)
    (x : Nat × Bytes) (f : Frame (Body dB wB)), j + n ≤ m + 1 → j + n ≤ 256 →
    x ∈ envelopes dB wB label i j tp → (parseEnvelope dB wB m label x).frame? = some f →
    f.name = i
  | _, _, .nil, _, _, _, _, hx, _ => by simp [envelopes] at hx
  | _, j, .cons b rest, x, f, h1, h2, hx, hf => by
    simp only [envelopes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have e := parse_encode (m := m) label ⟨i, j, b⟩ hl lo hi (by simp; omega) (by simp; omega)
      have e' : parseEnvelope dB wB m label (j, encodeEnvelope dB wB label ⟨i, j, b⟩) =
          .frame ⟨i, j, b⟩ := e
      rw [e'] at hf
      simp only [Arrival.frame?, Option.some.injEq] at hf
      rw [← hf]
    · exact envelopes_name label i hl lo hi (j + 1) rest x f (by omega) (by omega) hx hf

end Honest

section Honest2

/-- **An honest round is accepted.** For any widths, any number `m + 1 ≤ 256` of routes, any
hash function and any round value: if the `m + 1` envelopes carry, in route order, the value
split by any masks and the tag of the value under Bob's mask split by any masks, the label has
8 bytes, the name can start a round, Bob holds that mask and the limit is not reached, then the
window ends with the tuple of that name full and Bob accepts it with the fields of `derive` and
the confirmation frame `name ‖ ack`. The hypotheses of the decision theorem are therefore
reachable at every width, including those of `IC-PILOT-3`. -/
theorem window_honest {dB wB m : Nat} (hash : RawB dB wB → BitVec (8 * wB)) (cfg : Config)
    (label : Bytes) (st : State wB) (i : Nat) (pad : BitVec (8 * wB)) (raw : RawB dB wB)
    (masks : Tape (RawB dB wB) m) (tmasks : Tape (BitVec (8 * wB)) m)
    (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 31) (routes : m + 1 ≤ 256)
    (hp : maskOf st.masks i = some pad) (room : atLimit cfg st.checks = false) :
    (window m hash cfg label [] st (envelopes dB wB label i 0
      (zipT (Multipath.split raw masks) (Multipath.split (WC.tag hash pad raw) tmasks)))).outcome =
      .complete i (.accepted (derive raw) (bigBytes 4 i ++ toBytes wB (derive raw).ack)) := by
  have hi32 : i < 2 ^ 32 := Nat.lt_trans hi (by decide)
  generalize htp : zipT (Multipath.split raw masks) (Multipath.split (WC.tag hash pad raw) tmasks)
    = tp
  generalize hin : envelopes dB wB label i 0 tp = inputs
  have hpar : parsed dB wB m label inputs = Frames.framesOf i 0 tp := by
    rw [← hin]; exact parsed_envelopes label i hl lo hi32 0 tp (by omega) (by omega)
  have whole : gather i (m + 1) 0 (Frames.framesOf i 0 tp) = some tp := by
    have e := Frames.gather_whole i 0 tp []
    simpa using e
  generalize hr : window m hash cfg label [] st inputs = r
  cases ho : r.outcome with
  | incomplete =>
    have e := (window_incomplete inputs [] st [] r (represents_nil _)
      (nonefull_nil _ (Nat.succ_pos m)) hr ho).2.2.2 i
    rw [List.nil_append, hpar, whole] at e
    contradiction
  | complete i' d =>
    obtain ⟨_, _, _, ⟨x, f, hx, hf, fi⟩, t, ht, hd, _, _⟩ :=
      window_complete inputs [] st [] r i' d (represents_nil _)
        (nonefull_nil _ (Nat.succ_pos m)) hr ho
    have xin : x ∈ inputs := List.mem_of_getElem? hx
    rw [← hin] at xin
    have fn := envelopes_name label i hl lo hi32 0 tp x f (by omega) (by omega) xin hf
    have ii : i' = i := fi.symm.trans fn
    subst ii
    have tt : t = tp := by
      have e := gather_append_some i' (parsed dB wB m label (inputs.take r.used))
        (parsed dB wB m label (inputs.drop r.used)) (m + 1) 0 t (by simpa using ht)
      have e2 : parsed dB wB m label (inputs.take r.used) ++
          parsed dB wB m label (inputs.drop r.used) = parsed dB wB m label inputs := by
        simp only [parsed]; rw [← List.filterMap_append, List.take_append_drop]
      rw [e2, hpar, whole] at e
      exact (Option.some.inj e).symm
    subst tt
    rw [decide_check hash cfg st i' t (by omega) room pad hp, ← htp, firsts_zipT, seconds_zipT,
      Pilot.receiveVeiled_honest] at hd
    simp only [Prod.mk.injEq] at hd
    rw [← hd.1]

end Honest2

/-! ## The profile `IC-PILOT-3` -/

section Pilot3

/-- The first `bits` bits of a key, most significant bit of the first byte first. -/
def keyBits (bits : Nat) (key : Bytes) : List Bool :=
  (Toeplitz.blist (ofBytes (8 * key.length) key)).take bits

/-- The round hash of `IC-PILOT-3`: the Toeplitz hash with tags of 64 bits over the round value
of 1,056 bytes, keyed by the first `8448 + 63` bits of the 1,064-byte round-hash key (section 4
of the specification; the same key bits as in `pilot/Vectors.lean`). -/
def pilot3Hash (roundKey : Bytes) : RawB 1024 8 → BitVec (8 * 8) :=
  Toeplitz.hash 64 (keyBits (8448 + 63) roundKey)

/-- **The reference receiver of `IC-PILOT-3`** for one assembly window: 1,024-byte blocks,
8-byte tags, confirmation strings and masks, three routes. The bench runs this function on the
bytes of the envelopes (`pilot/Receiver.lean`). -/
def pilot3Receiver (roundKey : Bytes) (cfg : Config) (label : Bytes)
    (buf : Buffer (Body 1024 8)) (st : State 8) (inputs : List (Nat × Bytes)) : Result 1024 8 :=
  window 2 (pilot3Hash roundKey) cfg label buf st inputs

/-- The sizes of `IC-PILOT-3` as in section 5 of the specification: a round value of 1,056
bytes, a route frame of 1,068 bytes. -/
theorem pilot3_sizes : rawLen 1024 8 = 1056 ∧ frameLen 1024 8 = 1068 := ⟨rfl, rfl⟩

/-- `window_incomplete` for the reference receiver of `IC-PILOT-3`. -/
theorem pilot3_incomplete (roundKey : Bytes) (cfg : Config) (label : Bytes)
    (inputs : List (Nat × Bytes)) (buf : Buffer (Body 1024 8)) (st : State 8)
    (fs : List (Frame (Body 1024 8))) (r : Result 1024 8)
    (rep : Represents (2 + 1) buf fs) (nf : NoneFull (2 + 1) fs)
    (hr : pilot3Receiver roundKey cfg label buf st inputs = r) (h : r.outcome = .incomplete) :
    r.used = inputs.length ∧ r.state = st ∧
      Represents (2 + 1) r.buffer (fs ++ parsed 1024 8 2 label inputs) ∧
      NoneFull (2 + 1) (fs ++ parsed 1024 8 2 label inputs) :=
  window_incomplete inputs buf st fs r rep nf hr h

/-- `window_complete` for the reference receiver of `IC-PILOT-3`, with the Toeplitz round hash:
the decision is that of `decideRound` with `pilot3Hash` on the assembled tuple, and by
`decide_check` it is `receiveVeiled` with that hash whenever the check is reached. -/
theorem pilot3_complete (roundKey : Bytes) (cfg : Config) (label : Bytes)
    (inputs : List (Nat × Bytes)) (buf : Buffer (Body 1024 8)) (st : State 8)
    (fs : List (Frame (Body 1024 8))) (r : Result 1024 8) (i : Nat) (d : Decision 1024 8)
    (rep : Represents (2 + 1) buf fs) (nf : NoneFull (2 + 1) fs)
    (hr : pilot3Receiver roundKey cfg label buf st inputs = r) (h : r.outcome = .complete i d) :
    0 < r.used ∧ r.used ≤ inputs.length ∧
      NoneFull (2 + 1) (fs ++ parsed 1024 8 2 label (inputs.take (r.used - 1))) ∧
      (∃ x f, inputs[r.used - 1]? = some x ∧
        (parseEnvelope 1024 8 2 label x).frame? = some f ∧ f.name = i) ∧
      ∃ t, gather i (2 + 1) 0 (fs ++ parsed 1024 8 2 label (inputs.take r.used)) = some t ∧
        decideRound (m := 2) (pilot3Hash roundKey) cfg st i t = (d, r.state) ∧
        Represents (2 + 1) r.buffer
          ((fs ++ parsed 1024 8 2 label (inputs.take r.used)).filter (fun f => f.name != i)) ∧
        NoneFull (2 + 1)
          ((fs ++ parsed 1024 8 2 label (inputs.take r.used)).filter (fun f => f.name != i)) :=
  window_complete inputs buf st fs r i d rep nf hr h

/-- `window_honest` for the reference receiver of `IC-PILOT-3`: an honest round of three
envelopes is accepted at the real widths of the profile. -/
theorem pilot3_honest (roundKey : Bytes) (cfg : Config) (label : Bytes) (st : State 8) (i : Nat)
    (pad : BitVec (8 * 8)) (raw : RawB 1024 8) (masks : Tape (RawB 1024 8) 2)
    (tmasks : Tape (BitVec (8 * 8)) 2) (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2 ^ 31)
    (hp : maskOf st.masks i = some pad) (room : atLimit cfg st.checks = false) :
    (pilot3Receiver roundKey cfg label [] st (envelopes 1024 8 label i 0
      (zipT (Multipath.split raw masks)
        (Multipath.split (WC.tag (pilot3Hash roundKey) pad raw) tmasks)))).outcome =
      .complete i (.accepted (derive raw) (bigBytes 4 i ++ toBytes 8 (derive raw).ack)) :=
  window_honest (pilot3Hash roundKey) cfg label st i pad raw masks tmasks hl lo hi (by decide)
    hp room

end Pilot3

end Receiver
end Retry
