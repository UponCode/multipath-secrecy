import Audit

/-!
Prints the arguments for `leanexport`: the project modules, then `--`, then all public theorems.
Used only by the script `scripts/check.sh`.
-/

open Lean Elab Command

elab "#print_export_args" : command => do
  let env ← getEnv
  let theorems := (projectConstants env).filterMap fun (name, info) =>
    match info with
    | .thmInfo _ =>
      let s := toString name
      if name.isInternal || isPrivateName name || s.contains '«' || s.contains ' ' then none
      else some s
    | _ => none
  let sorted := theorems.qsort (· < ·)
  IO.println (String.intercalate " " (projectModules.map toString) ++ " -- " ++
    String.intercalate " " sorted.toList)

#print_export_args
