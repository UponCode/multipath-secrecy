import Lean
import PilotWire
import Toeplitz
import Records
import Transfer
import Rule
import Ticket

set_option autoImplicit false

/-! Public cross-language vectors for the five bench profiles. Both attempts of each profile
use the project's actual functions with the profile's widths: `IC-PILOT-1` is the matrix hash with
a 32-byte block, `IC-PILOT-2` is the Toeplitz hash (`Toeplitz.hash`) with a 1024-byte block,
`IC-PILOT-3` is the same with the tag split into three shares (`Retry.Pilot.receiveVeiled`): there
is no public header, and each route frame carries a share of the value and a share of the tag.
`IC-PILOT-4` is the same on two routes, `IC-PILOT-5` is on three routes with a tag, a confirmation
and masks of 128 bits each. The fixed stream serves only to make the result reproducible. -/

namespace PilotVectors

open Retry.Pilot
open Lean (Json toJson)

private def sample (offset count : Nat) : Nat :=
  (List.range count).foldl (fun acc j =>
    let i := offset + j
    acc * 256 + (37 + 73 * i + 19 * (i / 7) + i / 251) % 256) 0

private def matrix : (n : Nat) → Nat → WC.Tape (BitVec 64) n
  | 0, _ => .nil
  | n+1, i => .cons (BitVec.ofNat 64 (sample i 8)) (matrix n (i + 8))

/-- Toeplitz hash key: the first `bits` bits of the public stream, starting at byte `offset`.
In storage the key occupies a whole number of bytes; the last bit of the last byte is not read. -/
private def keyBits (bits offset : Nat) : List Bool :=
  let bytes := (bits + 7) / 8
  (Toeplitz.blist (BitVec.ofNat (8 * bytes) (sample offset bytes))).take bits

private def digit (i : Nat) : Char := Char.ofNat (if i < 10 then 48 + i else 87 + i)

private def hex (bs : List (BitVec 8)) : String :=
  String.ofList (bs.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

private def field (width n : Nat) : String := hex (lowBytes width n).reverse

private def nameHex (x : Retry.Devices.Name) : Except String String :=
  match encodeName x with
  | some bs => .ok (hex bs)
  | none => .error "name does not fit"

/-- A tape of `n` values: `f i`, `f (i + 1)`, and so on. -/
private def tapeOf {α : Type} (f : Nat → α) : (n : Nat) → Nat → WC.Tape α n
  | 0, _ => .nil
  | n+1, i => .cons (f i) (tapeOf f n (i + 1))

private def listOf {α : Type} : {n : Nat} → WC.Tape α n → List α
  | _, .nil => []
  | _, .cons x rest => x :: listOf rest

/-- One attempt: a data block of `d` bits; the tag, confirmation and masks are `w` bits each;
`m + 1` routes. The round output takes `d / 8 + 4 * (w / 8)` bytes. In the public stream, from
byte `offset`, lie the attempt's value followed by `m` masks of the value. With `veiled`, right
after them come `m` tag masks: the tag is split into `m + 1` shares and there is no header. -/
private def roundVector (veiled : Bool) (d w m : Nat) (rh : Raw d w w w → BitVec w)
    (dh : BitVec d → BitVec w)
    (x : Retry.Devices.Name) (aPad bPad : BitVec w) (offset : Nat) :
    Except String (Json × Material d w w w × Material d w w w) := do
  let wide := w / 8
  let size := d / 8 + 4 * wide
  let idHex ← nameHex x
  let left ← nameHex (.kid x false)
  let right ← nameHex (.kid x true)
  let raw : Raw d w w w := BitVec.ofNat _ (sample offset size)
  let masks : WC.Tape (Raw d w w w) m :=
    tapeOf (fun i => BitVec.ofNat _ (sample (offset + (i + 1) * size) size)) m 0
  let shares := Multipath.split raw masks
  let t := WC.tag rh aPad raw
  let localFields : Material d w w w := derive raw
  let tagMasks : WC.Tape (BitVec w) m :=
    tapeOf (fun j => BitVec.ofNat w (sample (offset + (m + 1) * size + j * wide) wide)) m 0
  let tags := Multipath.split t tagMasks
  let some bob :=
      (if veiled then receiveVeiled (d := d) (v := w) (c := w) (w := w) rh bPad shares tags
       else receive (d := d) (v := w) (c := w) (w := w) rh bPad shares t)
    | throw "Bob rejected the reference vector"
  if bob.ack != localFields.ack then throw "confirmation differs"
  let toBob := rank x % 2 == 0
  let (sender, recipient) := if toBob then (localFields, bob) else (bob, localFields)
  let message : BitVec d := BitVec.ofNat d (sample (offset + (m + 1) * size) (d / 8))
  let packet := KeyUse.sealPacket dh sender.chunk message
  if KeyUse.openPacket dh recipient.chunk packet != some message then throw "data differ"
  let routes := ((listOf shares).zip (listOf tags)).map (fun (s, ts) =>
    idHex ++ field size s.toNat ++ (if veiled then field wide ts.toNat else ""))
  return (Json.mkObj [
    ("id", toJson idHex), ("children", toJson [left, right]),
    ("direction", toJson (if toBob then "alice-to-bob" else "bob-to-alice")),
    ("header", toJson (if veiled then "" else idHex ++ field wide t.toNat)),
    ("shares", toJson routes),
    ("ack", toJson (idHex ++ field wide bob.ack.toNat)),
    ("plaintext", toJson (field (d / 8) message.toNat)),
    ("data", toJson (idHex ++ field (d / 8) packet.1.toNat ++ field wide packet.2.toNat))],
    localFields, bob)

/-- Two consecutive attempts of one profile: root 0, then its second child. The root's mask
lies in the public stream from byte `padOffset`. -/
private def profile (name : String) (veiled : Bool) (d w m : Nat)
    (rh : Raw d w w w → BitVec w) (dh : BitVec d → BitVec w) (padOffset : Nat) :
    Except String Json := do
  let root : Retry.Devices.Name := .root 0
  let pad := BitVec.ofNat w (sample padOffset (w / 8))
  let (r0, a, b) ← roundVector veiled d w m rh dh root pad pad 10000
  let (r1, _, _) ← roundVector veiled d w m rh dh (.kid root true) a.second b.second 20000
  return Json.mkObj [("profile", toJson name), ("rounds", toJson [r0, r1])]

/-- The bytes of the public stream as a list, starting at byte `offset`. -/
private def bytesOf (offset count : Nat) : List (BitVec 8) :=
  (lowBytes count (sample offset count)).reverse

private def blockJson (b : Records.Block (BitVec 8)) : List (String × Json) :=
  [("seq", toJson b.seq), ("last", toJson b.last), ("body", toJson (hex b.body))]

/-- Reference vectors of the record layer: a block as text (`Records.encode`) and the output by
blocks in order of arrival (`Records.released`). -/
private def recordVectors : Json :=
  let blocks : List (Nat × Records.Block (BitVec 8)) := [
    (1024, ⟨0, false, bytesOf 30000 1018⟩), (1024, ⟨1, true, bytesOf 31018 5⟩),
    (1024, ⟨70000, true, []⟩), (32, ⟨4294967295, false, bytesOf 32000 26⟩)]
  let arrivals : List (List (Records.Block (BitVec 8))) := [
    [⟨2, true, []⟩, ⟨1, true, [3]⟩, ⟨2, true, []⟩, ⟨0, false, [1, 2]⟩],
    [⟨0, false, [1, 2]⟩, ⟨2, true, []⟩],
    [⟨1, true, [7]⟩, ⟨0, true, [9]⟩, ⟨0, false, [1]⟩],
    [⟨3, true, bytesOf 33000 4⟩, ⟨0, false, bytesOf 33004 3⟩, ⟨1, false, []⟩, ⟨2, true, [0, 0]⟩]]
  Json.mkObj [
    ("blocks", toJson (blocks.map fun (size, b) =>
      Json.mkObj (("size", toJson size) :: ("text", toJson (hex (Records.encode size b))) ::
        blockJson b))),
    ("streams", toJson (arrivals.map fun ins =>
      Json.mkObj [("blocks", toJson (ins.map fun b => Json.mkObj (blockJson b))),
        ("released", toJson ((Records.released ins).map hex))]))]

/-- The rollover receipt as the bench computes it, in the form `Retry.Ticket.maskedRho`: a
function of all bits of the three pad parts except the last `parts * w`, added modulo two to the
last `parts * w` bits. The function consists of Toeplitz tags of `w` bits over `parts` pieces of
text of `size` bytes each, under a key made of the bits right after the secret; the text is the
rollover fields (control block prefix, version, purpose, profile code, roles, marks of the two
sessions), the secret of `seedBytes` bytes, and zeros. -/
private def receiptBits (w parts size seedBytes code : Nat) (old new : List Nat)
    (pads : List (BitVec 8192)) : List Bool :=
  let head : List Nat := [0x49, 0x43, 0x2D, 0x43, 0x54, 0x4C, 2, 6, code, 1, 2] ++ old ++ new
  let F : List Bool → List Bool := fun x =>
    let key := (x.drop (8 * seedBytes)).take (8 * size + w - 1)
    let text := head.flatMap (fun byte => Toeplitz.blist (BitVec.ofNat 8 byte)) ++
      x.take (8 * seedBytes)
    let text := text ++ List.replicate (parts * (8 * size) - text.length) false
    (List.range parts).flatMap fun j =>
      Toeplitz.blist (Toeplitz.tz w ((text.drop (j * (8 * size))).take (8 * size)) key)
  Retry.Ticket.maskedRho (3 * 8192 - parts * w) F pads

/-- Layout of the rollover secret: three pad parts from the public stream, cut according to the
bench layout (`Retry.Transfer.cutDB`, `cutKB`, `cutPB`) for a tag of `tagBytes` bytes. For
checking against the device: the tags of the samples under both keys with a zero mask, eight
masks, and a receipt of `parts` pieces of `size` bytes for the session marks `old` and `new`. -/
private def layoutVector (name : String) (tagBytes parts size code : Nat) : Json :=
  let w := 8 * tagBytes
  let rawBytes := 1024 + 4 * tagBytes
  let a := 8192 - 1 + w
  let b := 8 * rawBytes - 1 + w
  let pads : List (BitVec 8192) := [0, 1, 2].map fun i =>
    BitVec.ofNat 8192 (sample (40000 + 1024 * i) 1024)
  let dataKey := Retry.Transfer.cutDB a pads
  let roundKey := Retry.Transfer.cutKB a b pads
  let masks := Retry.Transfer.cutPB (w := w) a b 8 pads
  let message : BitVec 8192 := BitVec.ofNat 8192 (sample 50000 1024)
  let raw : BitVec (8 * rawBytes) := BitVec.ofNat (8 * rawBytes) (sample 60000 rawBytes)
  let old : List Nat := (List.range 8).map (· + 1)
  let new : List Nat := (List.range 8).map (· + 17)
  let receipt := receiptBits w parts size ((a + 1 + b + 1 + 8 * w) / 8) code old new pads
  Json.mkObj [
    ("profile", toJson name),
    ("pads", toJson (pads.map fun x => field 1024 x.toNat)),
    ("message", toJson (field 1024 message.toNat)),
    ("data_tag", toJson (field tagBytes (Toeplitz.hash w dataKey message).toNat)),
    ("raw", toJson (field rawBytes raw.toNat)),
    ("round_tag", toJson (field tagBytes (Toeplitz.hash w roundKey raw).toNat)),
    ("masks", toJson (masks.map fun cell => match cell.1 with
      | some x => field tagBytes x.toNat
      | none => "")),
    ("old_session", toJson (hex (old.map (BitVec.ofNat 8)))),
    ("new_session", toJson (hex (new.map (BitVec.ofNat 8)))),
    ("receipt_parts", toJson parts), ("receipt_part_bytes", toJson size),
    ("receipt", toJson (field (parts * tagBytes)
      (receipt.foldl (fun acc bit => 2 * acc + bit.toNat) 0)))]

/-- The rollover rule over a device ledger (`Retry.Rule`): from a list of ledger events it gives
the round names in order of delivery, the names of the keys that Alice's device holds, the three
named keys, and the ticket key. There are eight initial masks, as in the bench. -/
private def ruleCase (evs : List Retry.Resume.Ev) : Json :=
  let s := Retry.Resume.run (Retry.Resume.init 8) evs
  let names := Retry.Transfer.benchNames 8 s.tries
  let order := Retry.Transfer.benchOrder names (fun k => Retry.Resume.holdsA s k)
    s.tries.length
  let name := fun (k : Nat) => names.getD k 0
  Json.mkObj [
    ("rounds", toJson names),
    ("confirmed", toJson (((List.range s.tries.length).filter
      (fun k => Retry.Resume.holdsA s k)).map name)),
    ("named", toJson ((order.take 3).map name)),
    ("carrier", toJson (((order.drop 3).take 1).map name))]

/-- Two runs: five rounds under the names 9, 8, 18, 16, 19 in this order, each with a matching
answer received; and the same rounds, but the answer to the round named 16 did not reach Alice. -/
private def ruleVectors : Json :=
  let full : List Retry.Resume.Ev :=
    [.attempt 1 true, .confirm 1 true, .attempt 0 true, .confirm 0 true,
     .attempt 8 true, .confirm 8 true, .attempt 10 true, .confirm 10 true,
     .attempt 9 true, .confirm 9 true]
  let lost : List Retry.Resume.Ev :=
    [.attempt 1 true, .confirm 1 true, .attempt 0 true, .confirm 0 true,
     .attempt 8 true, .confirm 8 true, .attempt 10 true,
     .attempt 9 true, .confirm 9 true]
  toJson [ruleCase full, ruleCase lost]

/-- Everything about the rollover: the layout for 64- and 128-bit tags and the key rule. -/
private def rolloverVector : Json :=
  Json.mkObj [("layout3", layoutVector "IC-PILOT-3" 8 3 880 3),
    ("layout5", layoutVector "IC-PILOT-5" 16 4 720 5),
    ("layout6", layoutVector "IC-PILOT-6" 16 4 720 6), ("rule", ruleVectors)]

/-- Preload order in all profiles: the data hash key, the round hash key, eight masks. Profiles
`IC-PILOT-3` and `IC-PILOT-4` are preloaded the same way as `IC-PILOT-2`. In `IC-PILOT-5` and `IC-PILOT-6` the
hash keys and masks are longer: the tag takes 128 bits. -/
def vectors : Except String Json := do
  let p1 ← profile "IC-PILOT-1" false 256 64 2 (AuthRound.bitHash (matrix 512 2048))
    (AuthRound.bitHash (matrix 256 0)) 6144
  let p2 ← profile "IC-PILOT-2" false 8192 64 2 (Toeplitz.hash 64 (keyBits (8448 + 63) 1032))
    (Toeplitz.hash 64 (keyBits (8192 + 63) 0)) 2096
  let p3 ← profile "IC-PILOT-3" true 8192 64 2 (Toeplitz.hash 64 (keyBits (8448 + 63) 1032))
    (Toeplitz.hash 64 (keyBits (8192 + 63) 0)) 2096
  let p4 ← profile "IC-PILOT-4" true 8192 64 1 (Toeplitz.hash 64 (keyBits (8448 + 63) 1032))
    (Toeplitz.hash 64 (keyBits (8192 + 63) 0)) 2096
  let p5 ← profile "IC-PILOT-5" true 8192 128 2 (Toeplitz.hash 128 (keyBits (8704 + 127) 1040))
    (Toeplitz.hash 128 (keyBits (8192 + 127) 0)) 2144
  let p6 ← profile "IC-PILOT-6" true 8192 128 1 (Toeplitz.hash 128 (keyBits (8704 + 127) 1040))
    (Toeplitz.hash 128 (keyBits (8192 + 127) 0)) 2144
  return Json.mkObj [("profiles", toJson [p1, p2, p3, p4, p5, p6]), ("records", recordVectors),
    ("rollover", rolloverVector)]

end PilotVectors

def main : IO Unit :=
  match PilotVectors.vectors with
  | .ok v => IO.println v.compress
  | .error msg => throw (IO.userError msg)
