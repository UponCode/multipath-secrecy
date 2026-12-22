import BCRun.Rolled
import BCRun.Opened
import HostWidth

set_option autoImplicit false

/-! What `Endpoint.__init__` tests in a store and the translation leaves to `mayRefuse`. -/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store)

/-- **What an undisturbed opening needs of the store.** One part for every test of `Endpoint.__init__`: `keys` (the widths in `config`), `allotted`,
`starts`, `floor`, `phase`, `outstanding` (the rows of `options`), `recovery` (the widths and the first bytes of a pending control send; its name is
compared by the translation too). `generation`: SQLite can store the next one. `names`: no block has a name that no round can give; then `loaded` is 0.
The mark is not here, nor that it equals the mark of the anchor: the translation makes that test itself. -/
structure Loads (z : Store) : Prop where
  roundKey : z.dev.roundKey.length = 1104
  dataKey : z.dev.dataKey.length = 1040
  allotted : Allotted z.dev.label z.dev.depth z.dev.startCap z.dev.sessionCap
  starts : z.dev.starts ≤ z.dev.startCap
  floor : z.dev.floor < 2147483648
  phase : z.dev.phase ≤ 2 ∧ (z.role = .alice → z.dev.phase = 0) ∧ (z.dev.phase = 2 → z.dev.depth ≠ 0)
  outstanding : z.dev.outstanding = 0 ∨ z.role = .alice ∧ 8 ≤ z.dev.outstanding ∧ z.dev.outstanding < 2147483648
  recovery : z.role = .alice → ∀ x ∈ z.dev.recovery, Host.RowSized .alice x
  generation : z.generation + 1 < 9223372036854775808
  names : ∀ x ∈ z.dev.chunks, x.1 < 2147483648

/-- The steps that only read leave it as it is: they write the mark. -/
theorem Loads.mark {z : Store} (h : Loads z) (m : Nat) : Loads {z with mark := m} := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

theorem Loads.keep {r : Ref} {w w' : World} (h : ∀ z, w.store r = some z → Loads z) {x : Store} (hx : w.store r = some x) (k : OnlyRead r w w') :
    ∀ z, w'.store r = some z → Loads z := fun z hz => by
  obtain ⟨m, hm⟩ := k.store x hx
  rw [hm] at hz; injection hz with hz; subst hz
  exact (h x hx).mark m

/-- A store that has just been made (`create`, or `_new_store` before and after its files get their final names) can be opened. -/
theorem Loads.made {role : Host.Role} {seed : Host.Bytes} {label checks answers depth starts cap i : Nat} {o : Option Host.Opening}
    (hs : seed.length = 2272) (al : Allotted label depth starts cap) :
    Loads (Host.madeStore role seed label checks answers o depth starts cap i) := by
  refine ⟨?_, ?_, al, Nat.zero_le _, Nat.zero_lt_succ _, ?_, .inl rfl, fun _ _ h => absurd h List.not_mem_nil, (by decide : 0 + 1 < 9223372036854775808), fun _ h => absurd h List.not_mem_nil⟩
  · show (Host.slice seed 1040 2144).length = 1104
    simp only [Host.slice, List.length_take, List.length_drop, hs]; decide
  · show (Host.slice seed 0 1040).length = 1040
    simp only [Host.slice, List.length_take, List.length_drop, hs]; decide
  · show (if depth ≠ 0 ∧ role = .bob then 2 else 0) ≤ 2 ∧ (role = .alice → (if depth ≠ 0 ∧ role = .bob then 2 else 0) = 0) ∧
      ((if depth ≠ 0 ∧ role = .bob then 2 else 0) = 2 → depth ≠ 0)
    cases role <;> by_cases h : depth = 0 <;> simp [h]
end BCRun
