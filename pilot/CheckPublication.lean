import StreamCommit

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Commit

def fields (s : Ledger) : List Nat :=
  let p := s.site.point
  let rows := s.spent.mergeSort fun a b =>
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
  [p.epoch,p.serial,p.sender,p.receiver,s.site.owner,s.site.revoked.toNat,s.stamp] ++
    rows.flatMap fun b => [b.1,b.2]

def advanceLine (s : Ledger) (line : String) : Option Ledger := do
  let op :: id :: epoch :: seqNo :: a :: b :: ok :: next :: n :: rest :=
    (← (line.splitOn " ").mapM String.toNat?) | none
  let m :: tail := rest.drop n | none
  guard (op ≤ 3 && n ≤ 2 && m ≤ tail.length)
  let r : Request := ⟨op,id,⟨epoch,seqNo,a,b⟩,rest.take n,next,tail.take m⟩
  let result := commit s r
  guard (ok == (permits s r).toNat && tail.drop m == fields result)
  return result

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one ledger fixture required")
  let data ← IO.FS.readFile file
  let mut state := initial
  let mut n := 0
  for line in data.trimAscii.toString.splitOn "\n" do
    let some next := advanceLine state line.trimAscii.toString |
      throw (IO.userError s!"registry mismatch at {n}")
    n := n+1
    state := next
  unless state.site.revoked && state.spent.length == 8 do
    throw (IO.userError "missing retirement or incomplete spend history")
  IO.println s!"validated {n} site operations"
