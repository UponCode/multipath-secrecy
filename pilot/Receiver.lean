import Lean
import RiskLimit

set_option autoImplicit false

/-! Reference window stream for IC-PILOT-3 (default) and IC-PILOT-6.
Each test case may set profile to 3 or 6. The label is eight bytes.
Profile 3 requires a 1064-byte round key and eight-byte masks.
Profile 6 requires a 1104-byte round key and sixteen-byte masks.
All fields and pairs are validated before printing any result. Envelopes
are passed whole to Landing.windows. Never log input values on failure. -/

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
    if xs.size != 2 then throw s!"{what} needs exactly two elements"
    let some a := xs[0]? | throw s!"{what} needs exactly two elements"
    let some b := xs[1]? | throw s!"{what} needs exactly two elements"
    return (← natOf what a, ← fromHex what (← strOf what b))

private def checkSizes (width keySize : Nat) (key label : Bytes) (masks : List (Nat × Bytes)) : Except String Unit := do
  if key.length != keySize then throw s!"round_key must be {keySize} bytes"
  if label.length != 8 then throw "label must be 8 bytes"
  for (k, (_, bs)) in (List.range masks.length).zip masks do
    if bs.length != width then throw s!"masks[{k}] must be {width} bytes"

private def decisionName {w : Nat} : Decision 1024 w → String
  | .noChildren => "no_children"
  | .limit => "limit"
  | .noMask => "no_mask"
  | .badTag => "bad_tag"
  | .accepted _ _ => "accepted"

private def ackOf {w : Nat} : Decision 1024 w → String
  | .accepted _ ack => toHex ack
  | _ => ""

/-- One window as printed. -/
private def windowJson {w : Nat} (r : Result 1024 w) : Json :=
  match r.outcome with
  | .incomplete => Json.mkObj [("outcome", "incomplete"), ("used", toJson r.used)]
  | .complete i d =>
    Json.mkObj [("outcome", "complete"), ("name", toJson i),
      ("decision", toJson (decisionName d)), ("ack", toJson (ackOf d)), ("used", toJson r.used)]

private def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | k :: ks => if n ≤ k then n :: k :: ks else k :: insertSorted n ks

private def sortNats (ns : List Nat) : List Nat := ns.foldr insertSorted []

private def executeCase (w m keySize : Nat)
    (hash : Bytes → RawB 1024 w → BitVec (8*w)) (c : Json) : Except String Json := do
  let name ← strOf "name" (← field c "name")
  let key ← hexField c "round_key"
  let label ← hexField c "label"
  let masks ← pairs c "masks"
  checkSizes w keySize key label masks
  let limit ← match ← field c "limit" with
    | Json.null => pure none
    | j => some <$> natOf "limit" j
  let strict ← (← field c "strict").getBool?.mapError fun _ => "strict must be a boolean"
  let checks ← natOf "checks" (← field c "checks")
  let inputs ← pairs c "inputs"
  let st : State w := ⟨masks.map (fun (n, bs) => (n, ofBytes (8 * w) bs)), checks⟩
  let rs := Retry.Landing.windows m (hash key) ⟨limit, strict⟩ label (inputs.length + 1)
    [] st inputs
  let buf := (rs.getLast?.map (·.buffer)).getD []
  let st' := (rs.getLast?.map (·.state)).getD st
  return Json.mkObj [("name", toJson name), ("windows", toJson (rs.map windowJson)),
    ("masks", toJson (sortNats (st'.masks.map (·.1)))), ("checks", toJson st'.checks),
    ("pending", toJson (sortNats (buf.map (·.1))))]

private def runCase (c : Json) : Except String Json := do
  let profile ← match c.getObjVal? "profile" with
    | .error _ => pure 3
    | .ok v => natOf "profile" v
  match profile with
  | 3 => executeCase 8 2 1064 pilot3Hash c
  | 6 => executeCase 16 1 1104 Retry.Renewal.Post.wideHash c
  | _ => throw "unsupported profile"

end ReceiverBench

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | do
    IO.eprintln "usage: lake env lean --run pilot/Receiver.lean CASES.json"
    return 2
  let read ← (IO.FS.readFile path).toBaseIO
  let .ok text := read | do
    IO.eprintln "the input file cannot be read"
    return 2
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
