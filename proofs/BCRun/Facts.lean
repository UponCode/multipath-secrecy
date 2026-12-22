import BCRun.Call

set_option autoImplicit false

/-!
The run of a captured code object through its source tree: `call_src` is the only place where the
proofs about functions use the theorems `SameRuns` of `PyBC.Gen`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

theorem gate_stopped {A : Type} (k : St → Except V A × St) (s : St) (h : s.mode ≠ .live) :
    gate k s = (.error haltV, s) := by
  unfold gate; split
  · rename_i q; exact absurd q h
  · rfl

theorem runTo_steps (O : Ops Obj St) (c : Code) (n : Nat) (r : Cfg Nat Obj St) :
    runTo O c n r = steps (c.step O) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | run pc d => simp only [runTo, steps, ih]
    | done o s => rw [steps_final (code_absorb O c) rfl]; rfl
    | stuck => rw [steps_final (code_absorb O c) rfl]; rfl

/-- An outcome of the machine is the value of `call`. -/
theorem call_done (C : Crypto) (d : Nat) (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V)
    (s : St) (c : Code) (hc : codeOf f i = some c) {o : Outcome Obj} {t : St} {n : Nat}
    (h : c.run (prims C (call C d) f y) args cells s n = .done o t) :
    call C (d + 1) f i y args cells s = give o t := by
  have ex : ∃ r : Outcome Obj × St, ∃ n, c.run (prims C (call C d) f y) args cells s n = .done r.1 r.2 :=
    ⟨(o, t), n, h⟩
  simp only [call, hc, ex, dite_true]
  obtain ⟨m, hm⟩ := ex.choose_spec
  have := final_eq (code_absorb _ c) hm h rfl rfl
  injection this with a b
  rw [a, b]

/-- **The bytecode through its tree.** If the source tree of a captured code object has a finished
run with the primitives `prims`, that is the value of `call` on the code object. -/
theorem call_src {src : Src} {cx : Around} {c : Code} (same : SameRuns src cx c) (C : Crypto)
    (d : Nat) (f : Fn) (i : Option Nat) (hc : codeOf f i = some c) (y : Yield) (args cells : List V)
    (s : St) (ha : args.length = src.params.length) (hl : cells.length = (src.closure cx.outer).length)
    {n : Nat} {o : Outcome Obj} {t : St}
    (h : src.run (prims C (call C d) f y) cx args cells s n = some (o, t)) :
    call C (d + 1) f i y args cells s = give o t := by
  obtain ⟨m, hm⟩ := ((same Obj St _ args cells s ha hl).1 o t).mp ⟨n, h⟩
  exact call_done C d f i y args cells s c hc hm

end BCRun
