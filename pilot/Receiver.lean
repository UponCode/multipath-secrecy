import Lean
import Receiver

set_option autoImplicit false

/-! The bench entry of the reference receiver of `IC-PILOT-3`.

`lake env lean --run pilot/Receiver.lean CASES.json` reads test cases, converts their
hexadecimal fields to bytes and runs `Retry.Receiver.pilot3Receiver` on the bytes of the
envelopes, window after window, until the inputs are used up. The proved function gets every
envelope whole, with the number of the input it arrived on; parsing, assembly and the decision
happen inside it. This file only converts the test input and prints the results.

A case is an object with `name`, `round_key` (1,064 bytes), `label` (8 bytes), `masks` (pairs of
a name and 8 bytes), `limit` (a number or null), `strict` (a boolean), `checks` (a number) and
`inputs` (pairs of an input number and the bytes of an envelope). Byte fields are lowercase
hexadecimal. The configuration must have the sizes of the profile (key 1,064 bytes, label and
masks 8 bytes); otherwise, or on any other input error, the program prints a message that names
the field and the position but no input value, and exits with code 2 without results. The bytes
of the envelopes are not checked here: they go to the receiver as they are. The output names,
for each window, the outcome, the name, the decision, the confirmation frame and the number of
inputs consumed; at the end, the names of the masks Bob holds, the counter and the names with a
partial tuple in the buffer. No key or mask value is printed. -/

namespace ReceiverBench

open Lean (Json toJson)
open Retry.Receiver

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Hexadecimal to bytes. An error names the field and the position, never the content. -/
private def fromHex (what : String) (s : String) : Except String Bytes :=
  let rec go : Nat → List Char → Except String Bytes
    | _, [] => .ok []
    | k, a :: b :: rest => do
      let some x := hexDigit a | throw s!"{what}: character {k} is not a hexadecimal digit"
      let some y := hexDigit b | throw s!"{what}: character {k + 1} is not a hexadecimal digit"
      let tail ← go (k + 2) rest
      return BitVec.ofNat 8 (16 * x + y) :: tail
    | _, [_] => .error s!"{what}: odd number of hexadecimal digits"
  go 0 s.toList

private def digit (i : Nat) : Char := Char.ofNat (if i < 10 then 48 + i else 87 + i)

private def toHex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- A field of an object; an error names the field and the expected kind, never the content. -/
private def field (j : Json) (key : String) : Except String Json :=
  (j.getObjVal? key).mapError fun _ => s!"field {key} is missing"

private def natOf (what : String) (j : Json) : Except String Nat :=
  j.getNat?.mapError fun _ => s!"{what} must be a natural number"

private def strOf (what : String) (j : Json) : Except String String :=
  j.getStr?.mapError fun _ => s!"{what} must be a string"

private def arrOf (what : String) (j : Json) : Except String (Array Json) :=
  j.getArr?.mapError fun _ => s!"{what} must be an array"

private def hexField (j : Json) (key : String) : Except String Bytes := do
  fromHex key (← strOf key (← field j key))

/-- Pairs of a number and hexadecimal bytes. -/
private def pairs (j : Json) (key : String) : Except String (List (Nat × Bytes)) := do
  let items ← arrOf key (← field j key)
  (items.toList.zip (List.range items.size)).mapM fun (p : Json × Nat) => do
    let item := p.1
    let what := s!"{key}[{p.2}]"
    let xs ← arrOf what item
    let some a := xs[0]? | throw s!"{what} needs two elements"
    let some b := xs[1]? | throw s!"{what} needs two elements"
    return (← natOf what a, ← fromHex what (← strOf what b))

/-- The configuration has exactly the sizes of `IC-PILOT-3`: a round-hash key of 1,064 bytes, a
session label of 8 bytes and masks of 8 bytes. The envelopes are not checked here: their bytes,
whatever they are, go to the receiver. -/
private def checkSizes (key label : Bytes) (masks : List (Nat × Bytes)) : Except String Unit := do
  if key.length != 1064 then throw "round_key must be 1064 bytes"
  if label.length != 8 then throw "label must be 8 bytes"
  for (k, (_, bs)) in (List.range masks.length).zip masks do
    if bs.length != 8 then throw s!"masks[{k}] must be 8 bytes"

private def decisionName : Decision 1024 8 → String
  | .noChildren => "no_children"
  | .limit => "limit"
  | .noMask => "no_mask"
  | .badTag => "bad_tag"
  | .accepted _ _ => "accepted"

private def ackOf : Decision 1024 8 → String
  | .accepted _ ack => toHex ack
  | _ => ""

/-- Run windows until the inputs are used up; at most `fuel` windows. -/
private def run (key : Bytes) (cfg : Config) (label : Bytes) :
    Nat → Buffer (Body 1024 8) → State 8 → List (Nat × Bytes) →
      List Json × Buffer (Body 1024 8) × State 8
  | 0, buf, st, _ => ([], buf, st)
  | fuel + 1, buf, st, inputs =>
    let r := pilot3Receiver key cfg label buf st inputs
    match r.outcome with
    | .incomplete =>
      ([Json.mkObj [("outcome", "incomplete"), ("used", toJson r.used)]], r.buffer, r.state)
    | .complete i d =>
      let here := Json.mkObj [("outcome", "complete"), ("name", toJson i),
        ("decision", toJson (decisionName d)), ("ack", toJson (ackOf d)),
        ("used", toJson r.used)]
      let rest := inputs.drop r.used
      if rest.isEmpty then ([here], r.buffer, r.state)
      else
        let (more, buf', st') := run key cfg label fuel r.buffer r.state rest
        (here :: more, buf', st')

private def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | k :: ks => if n ≤ k then n :: k :: ks else k :: insertSorted n ks

private def sortNats (ns : List Nat) : List Nat := ns.foldr insertSorted []

private def runCase (c : Json) : Except String Json := do
  let name ← strOf "name" (← field c "name")
  let key ← hexField c "round_key"
  let label ← hexField c "label"
  let masks ← pairs c "masks"
  checkSizes key label masks
  let limit ← match ← field c "limit" with
    | Json.null => pure none
    | j => some <$> natOf "limit" j
  let strict ← (← field c "strict").getBool?.mapError fun _ => "strict must be a boolean"
  let checks ← natOf "checks" (← field c "checks")
  let inputs ← pairs c "inputs"
  let st : State 8 := ⟨masks.map (fun (n, bs) => (n, ofBytes (8 * 8) bs)), checks⟩
  let (windows, buf, st') := run key ⟨limit, strict⟩ label (inputs.length + 1) [] st inputs
  return Json.mkObj [("name", toJson name), ("windows", toJson windows),
    ("masks", toJson (sortNats (st'.masks.map (·.1)))), ("checks", toJson st'.checks),
    ("pending", toJson (sortNats (buf.map (·.1))))]

end ReceiverBench

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | do
    IO.eprintln "usage: lake env lean --run pilot/Receiver.lean CASES.json"
    return 2
  let text ← IO.FS.readFile path
  -- The whole input is checked before anything is printed: on an error there is no result.
  match (do
      let j ← (Lean.Json.parse text).mapError fun _ => "the input is not valid JSON"
      let cases ← (j.getObjVal? "cases" >>= Lean.Json.getArr?).mapError
        fun _ => "the input needs an array cases"
      (cases.toList.zip (List.range cases.size)).mapM fun (p : Lean.Json × Nat) =>
        (ReceiverBench.runCase p.1).mapError fun msg => s!"case {p.2}: {msg}") with
  | .ok results =>
    IO.println (Lean.Json.mkObj [("cases", Lean.toJson results)]).compress
    return 0
  | .error msg =>
    IO.eprintln msg
    return 2
