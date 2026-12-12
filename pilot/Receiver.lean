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
hexadecimal. The output names, for each window, the outcome, the name, the decision, the
confirmation frame and the number of inputs consumed; at the end, the names of the masks Bob
holds, the counter and the names with a partial tuple in the buffer. No key or mask value is
printed. -/

namespace ReceiverBench

open Lean (Json toJson)
open Retry.Receiver

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def fromHex (s : String) : Except String Bytes :=
  let rec go : List Char → Except String Bytes
    | [] => .ok []
    | a :: b :: rest => do
      let some x := hexDigit a | throw s!"not hexadecimal: {s.take 16}"
      let some y := hexDigit b | throw s!"not hexadecimal: {s.take 16}"
      let tail ← go rest
      return BitVec.ofNat 8 (16 * x + y) :: tail
    | [_] => .error "odd number of hexadecimal digits"
  go s.toList

private def digit (i : Nat) : Char := Char.ofNat (if i < 10 then 48 + i else 87 + i)

private def toHex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

private def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

private def natField (j : Json) (key : String) : Except String Nat := do
  (← field j key).getNat?

private def hexField (j : Json) (key : String) : Except String Bytes := do
  fromHex (← (← field j key).getStr?)

private def pairs (j : Json) (key : String) : Except String (List (Nat × Bytes)) := do
  let items ← (← field j key).getArr?
  items.toList.mapM fun item => do
    let xs ← item.getArr?
    let some a := xs[0]? | throw "pair without first element"
    let some b := xs[1]? | throw "pair without second element"
    return (← a.getNat?, ← fromHex (← b.getStr?))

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
  let name ← (← field c "name").getStr?
  let key ← hexField c "round_key"
  let label ← hexField c "label"
  let masks ← pairs c "masks"
  let limit ← match ← field c "limit" with
    | Json.null => pure none
    | j => some <$> j.getNat?
  let strict ← (← field c "strict").getBool?
  let checks ← natField c "checks"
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
  match (do
      let j ← Lean.Json.parse text
      let cases ← (← j.getObjVal? "cases").getArr?
      cases.toList.mapM ReceiverBench.runCase) with
  | .ok results =>
    IO.println (Lean.Json.mkObj [("cases", Lean.toJson results)]).compress
    return 0
  | .error msg =>
    IO.eprintln msg
    return 2
