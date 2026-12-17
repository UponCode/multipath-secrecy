import StreamMachine

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Machine

/- Synthetic public traces. A line contains an initial prefix length, then
semicolon-delimited records of operation, name, interruption and observed names. -/

def initial (n : Nat) (managed : Bool) : Pair :=
  let pool : Pool := ⟨List.range' 8 8,[]⟩
  let start : Pair := ⟨⟨10,10,0,0,pool⟩,⟨⟨0,10⟩,pool⟩,10,managed⟩
  (List.range' 8 n).foldl (fun p i =>
    ([.start,.receive (.check i true),.finish i true] : List Command).foldl transition p) start

def convert (op i cut : Nat) : Option (List Command) := do
  let (cmd,alice) ← match op with
    | 0 => some (Command.start,true)
    | 1 => some (.receive (.check i true),false)
    | 2 => some (.receive (.check i false),false)
    | 3 => some (.finish i true,true)
    | 4 => some (.finish i false,true)
    | 5 => some (.receive (.fence i),false)
    | 6 => some (.settled,true)
    | 7 => some (.refused,false)
    | 8 => some ((if i == 0 then .restartAlice else .receive .reopen),i == 0)
    | _ => none
  guard (cut ≤ 4)
  return (if cut == 1 then [] else [cmd]) ++
    (if cut == 0 then [] else [if alice then .restartAlice else .receive .reopen])

def decode (s : String) : Option Record := do
  let nums ← (s.splitOn " ").mapM String.toNat?
  match nums with
  | op :: i :: cut :: shown => return (← convert op i cut,shown)
  | _ => none

def checkLine (managed : Bool) (line : String) : Option Nat := do
  let first :: rest := line.splitOn ";" | none
  let pre ← first.toNat?
  guard (pre ≤ 4 && !rest.isEmpty)
  let records ← rest.mapM decode
  guard (validate (initial pre managed) records)
  return records.length

def main (args : List String) : IO Unit := do
  let (path,managed) ← match args with
    | [path] => pure (path,false)
    | [path,"--managed"] => pure (path,true)
    | _ => throw (IO.userError "one fixture path and optional --managed required")
  let stream ← IO.FS.Handle.mk path .read
  let mut rows := 0
  let mut events := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let some n := checkLine managed line.trimAscii.toString |
      throw (IO.userError s!"trace {rows+1} failed validation")
    rows := rows+1
    events := events+n
  if rows == 0 then throw (IO.userError "empty fixture")
  IO.println s!"validated {rows} traces and {events} post-states"
