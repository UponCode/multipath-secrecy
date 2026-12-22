import PyBC.Main
import PyBC.Gen.Table

/-!
# Captured bytecode of the controller functions

For each of the 81 functions of `scripts/host_table.py` and their 28 nested code objects the files
`PyBC/Gen/*.lean`, written by `scripts/bytecode_dump.py`, hold the raw syntax tree, the code object
of CPython 3.13.14 (instructions, exception table, constants, names) and a theorem `SameRuns`: for
every meaning `Ops` of the primitive operations the tree and the code object have the same finished
runs, and the machine never reaches a state without a meaning.

* `Syntax`, `Eval` and `Machine` are the definitions to read: trees, their meaning, and the meaning
  of the instructions. `SameRuns` is at the top of `Main`.
* `Compile`, `Check`, `Sim`, `Pre`, `PreS`, `Steps`, `Correct*`, `Sound`, `Walk` are the proof that a
  successful check of a certificate gives `SameRuns`. The certificates come from
  `scripts/BytecodeCert.lean`, which is not trusted.
* `Gen/Table` lists the functions with their parameters, defaults and decorators.

Not covered here: argument binding, defaults and decorators, and the meaning of the primitives. They
are defined in `BCRun`.
-/
