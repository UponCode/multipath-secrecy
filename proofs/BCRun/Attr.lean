import Lean

/-! Sets of rewriting rules for the evaluation of source trees with the primitives of `BCRun`. -/

/-- Rules that evaluate `PyBC.Src.run` with the primitives. -/
register_simp_attr bc

/-- Rules that write a translated program as a sequence of single storage operations. -/
register_simp_attr tr
