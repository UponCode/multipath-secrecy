import BCRun.Prim
import PyBC.Gen.Values

set_option autoImplicit false

/-!
The constants of the program. `Prim.lean` holds them in three tables that the primitives read: `globals`, `constDicts` and
`pilot6Attrs`. `scripts/bytecode_dump.py` writes the values that the imported modules hold to `PyBC.Gen.Values`. The theorems say
that the tables contain these values and no others. So a constant that is changed in Python makes the dump report an old file, and
with the new file this module does not compile until `Prim.lean` is changed as well.

What the other names in `globals` denote (functions, classes, modules) is not a value that can be written down here;
`scripts/bytecode_account.py` compares those objects.
-/
namespace BCRun
open PyBC PyBC.Gen

deriving instance DecidableEq for Const, Consts
deriving instance DecidableEq for Held

/-- The constant, or the kind of profile, that a value of a table is; `none` for functions, classes and modules. -/
def shownConst : V → Option Held
  | .lit c => some (.const c)
  | .obj .pilot6 => some .pilot6
  | .obj .profile => some .profile
  | _ => none

/-- What a table says about the name `x`, if it is a constant or a profile. -/
def holds (table : List (Name × V)) (x : Name) : Option Held := (table.lookup x).bind shownConst

theorem lookup_mem {A : Type} : ∀ (l : List (Name × A)) (x : Name) (v : A), l.lookup x = some v → (x, v) ∈ l
  | (y, w) :: l, x, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      injection h with h
      rw [eq_of_beq e, h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem l x v h)

/-- A table that has the values of `held` and no others has exactly these. -/
theorem heldIn_iff (table : List (Name × V)) (held : List (Name × Held))
    (all : ∀ e ∈ held, holds table e.1 = some e.2)
    (only : ∀ e ∈ table.filterMap fun e => (shownConst e.2).map (e.1, ·), e ∈ held) (x : Name) (h : Held) :
    holds table x = some h ↔ (x, h) ∈ held := by
  refine ⟨fun k => ?_, fun k => all (x, h) k⟩
  unfold holds at k
  rcases e : table.lookup x with _ | v
  · rw [e] at k; cases k
  · rw [e] at k
    exact only (x, h) (List.mem_filterMap.mpr ⟨(x, v), lookup_mem _ _ _ e, by simp only [show shownConst v = some h from k, Option.map_some]⟩)

/-- **Global names.** A name that the captured code loads has in `globals` the constant that the running modules hold, and
`globals` contains no other constant. -/
theorem globals_held (x : Name) (h : Held) : holds globals x = some h ↔ (x, h) ∈ heldNames :=
  heldIn_iff globals heldNames (by decide +kernel) (by decide +kernel) x h

/-- **`PILOT_6`.** The same for the attributes of the profile. -/
theorem pilot6_held (x : Name) (h : Held) : holds pilot6Attrs x = some h ↔ (x, h) ∈ heldProfile :=
  heldIn_iff pilot6Attrs heldProfile (by decide +kernel) (by decide +kernel) x h

/-- `pilot6Attrs` has nothing but constants. -/
theorem pilot6_plain : ∀ e ∈ pilot6Attrs, (shownConst e.2).isSome = true := by decide +kernel

/-- **Constant dictionaries.** `constDicts` has the dictionaries of the running modules with the same entries in the same order. -/
theorem dicts_held : constDicts.map (fun d => (d.1, d.2.map fun e => (e.1, shownConst e.2))) =
    heldDicts.map fun d => (d.1, d.2.map fun e => (e.1, some e.2)) := by decide +kernel

/-- The global name of such a dictionary denotes it. -/
theorem dicts_named : heldDicts.all (fun d => match globals.lookup d.1 with | some (.obj (.mod x)) => x == d.1 | _ => false) = true := by
  decide +kernel

example : holds globals n!"MAX_COUNT" = some (.const (.int 9223372036854775807)) := by decide +kernel

end BCRun
