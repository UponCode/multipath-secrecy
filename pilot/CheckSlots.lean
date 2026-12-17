import StreamReturn

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Returns

/-!
Input contains a synthetic reservation start followed by one record per
successful release. The fixture has no lost replies. Each record gives the
epoch and names read back from the site and the public IDs returned by Python.
-/
def slotLine (base : Nat) (line : String) : Option (List KeyId) := do
  let epoch :: count :: xs := (← (line.splitOn " ").mapM String.toNat?) | none
  guard (0 < count && count ≤ xs.length)
  let blocks := (xs.take count).map fun n => (epoch, n)
  let expected := ids base 32 blocks
  guard ((xs.drop count) == expected.flatMap fun k => [k.1,k.2.1,k.2.2])
  return expected

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one slot fixture required")
  let data ← IO.FS.readFile file
  let header :: lines := data.trimAscii.toString.splitOn "\n" |
    throw (IO.userError "empty input")
  let some base := header.trimAscii.toString.toNat? | throw (IO.userError "missing base")
  let mut seen : List KeyId := []
  for line in lines do
    let some batch := slotLine base line.trimAscii.toString |
      throw (IO.userError "slot mismatch")
    seen := batch ++ seen
  unless seen.length == 256 && seen.eraseDups.length == seen.length do
    throw (IO.userError "missing or repeated slots")
  IO.println s!"validated {seen.length} public slot identifiers"
