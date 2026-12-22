import BCRun.StatusUse
import BCRun.Rows3
import BCRun.Raw.localBatch
import BCRun.Step

set_option autoImplicit false

/-! What `issue_local` and `fetch_local` need around `_local_batch`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Crypto)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem Marked.room {r : Ref} {w w1 : World} {k : Nat} {z : Store} (m : Marked r w w1) (hz : w.store r = some z)
    (h : Room r k w) : Room r k w1 := by
  intro z1 hz1
  rw [m.dev hz hz1]; exact h z hz

/-- The keys that have left the store show that it has changed. -/
theorem tally_changed {r : Ref} {w w1 : World} {z : Store} {k : Nat} (hz : w.store r = some z)
    (t : ∀ n, Tally r n w → Tally r (n + k) w1) (hk : 0 < k) (e : w1.store r = w.store r) : False := by
  obtain ⟨z1, h1, h2⟩ := t _ ⟨z, hz, rfl⟩
  rw [e, hz] at h1; cases h1
  omega

/-- `row[0]` -/
def firstOf (v : V) : V := match v with | .tup [x] => x | _ => noneV

def issueLocal_gen (C : Crypto) (k : Nat) (s : St) (ns : List Nat) :
    GenOf C .Core_issueLocal 0 [] k s (ns.map fun i => .tup [nat i]) firstOf where
  tgt := .name n!"row"
  itr := (.call (.attr (.attr (.name n!"ep") n!"db") n!"execute") (.cons (.const (.str n!"SELECT name FROM chunks WHERE name>=12 ORDER BY name LIMIT ?")) (.cons (.tuple (.cons (.name n!"blocks") .nil)) .nil)) [] .nil)
  elt := Core_issueLocal_0_elt
  cx := Core_issueLocal_0_around
  c := Core_issueLocal_0_code
  same := Core_issueLocal_0_same
  code := rfl
  sc := ⟨[dot0, n!"row"], [], [n!"self", n!"blocks", n!"ep", n!"names"], Core_issueLocal_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"row" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Core_issueLocal_0_elt, ht, firstOf]

theorem firstOf_rows (ns : List Nat) : (ns.map fun i => (.tup [nat i] : V)).map firstOf = ns.map nat := by
  rw [List.map_map]; rfl
theorem name_rows (ns : List Nat) : (ns.map fun i => [nat i]).map .tup = ns.map fun i => (.tup [nat i] : V) := by
  rw [List.map_map]; rfl

end BCRun
