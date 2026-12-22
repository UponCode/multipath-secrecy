import BCRun.BatchUse
import BCRun.Reads
import BCRun.Cells

set_option autoImplicit false

/-! The tests of `fetch_local`: `tuple(sorted(set(names))) != names` and the search for a missing block. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Crypto Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

attribute [bc] Option.bind_some

/-! ### Strictly ascending names -/

/-- Without repetitions, the first occurrence is kept. -/
def dedupN : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, n :: ns => if n ∈ acc then dedupN acc ns else dedupN (acc ++ [n]) ns

theorem memV_nat (n : Nat) : ∀ ns : List Nat, memV (nat n) (ns.map nat) = some (decide (n ∈ ns))
  | [] => rfl
  | m :: ns => by
    show (match eqV (nat n) (nat m) with | some true => some true | some false => memV (nat n) (ns.map nat) | none => none) = _
    rw [eqV_nat, memV_nat n ns]
    by_cases h : n = m <;> simp [h]
theorem distinct_nat : ∀ ns acc : List Nat, distinct (acc.map nat) (ns.map nat) = some ((dedupN acc ns).map nat)
  | [], _ => rfl
  | n :: ns, acc => by
    show (match memV (nat n) (acc.map nat) with
      | some true => distinct (acc.map nat) (ns.map nat)
      | some false => distinct (acc.map nat ++ [nat n]) (ns.map nat)
      | none => none) = _
    rw [memV_nat]
    unfold dedupN
    by_cases h : n ∈ acc
    · simp only [h, decide_true, ite_true]; exact distinct_nat ns acc
    · simp only [h, decide_false, ite_false]
      have := distinct_nat ns (acc ++ [n])
      rwa [List.map_append] at this
@[bc] theorem distinct_names (ns : List Nat) : distinct [] (ns.map nat) = some ((dedupN [] ns).map nat) := distinct_nat ns []

theorem dedupN_nodup : ∀ ns acc : List Nat, acc.Nodup → (dedupN acc ns).Nodup
  | [], _, h => h
  | n :: ns, acc, h => by
    unfold dedupN
    split
    · exact dedupN_nodup ns acc h
    · next k =>
      refine dedupN_nodup ns _ ?_
      rw [List.nodup_append]
      exact ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => k (e ▸ ha)⟩
theorem dedupN_id : ∀ ns acc : List Nat, (acc ++ ns).Nodup → dedupN acc ns = acc ++ ns
  | [], acc, _ => by simp [dedupN]
  | n :: ns, acc, h => by
    have h' : ((acc ++ [n]) ++ ns).Nodup := by simpa using h
    unfold dedupN
    rw [ite_eq_right, dedupN_id ns _ h']
    · simp
    · intro k
      rw [List.nodup_append] at h
      exact h.2.2 n k n List.mem_cons_self rfl

/-- The test of `fetch_local` on the names is the order `<` between all of them. -/
theorem sorted_names (ns : List Nat) : (dedupN [] ns).mergeSort = ns ↔ ns.Pairwise (· < ·) := by
  constructor
  · intro h
    have s := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (fun a b c => by simp; omega)
      (fun a b => by simp; omega) (dedupN [] ns)
    have n := (List.mergeSort_perm (dedupN [] ns) (fun a b : Nat => decide (a ≤ b))).nodup_iff.mpr
      (dedupN_nodup ns [] List.nodup_nil)
    rw [h] at s n
    exact (s.and n).imp fun ⟨a, b⟩ => by simp at a; omega
  · intro h
    have n : ns.Nodup := h.imp fun a => by omega
    rw [dedupN_id ns [] (by simpa using n)]
    exact List.mergeSort_of_pairwise (h.imp fun a => by simp; omega)

theorem eqVs_nat : ∀ a b : List Nat, eqVs (a.map nat) (b.map nat) = some (decide (a = b))
  | [], [] => by unfold eqVs; rfl
  | [], _ :: _ => by unfold eqVs; rfl
  | _ :: _, [] => by unfold eqVs; rfl
  | x :: a, y :: b => by
    show eqVs (nat x :: a.map nat) (nat y :: b.map nat) = _
    rw [eqVs_cons, eqV_nat, andEq_some, eqVs_nat a b]
    by_cases h : x = y <;> simp [h]
@[bc] theorem eqTop_names (s : St) (a b : List Nat) : eqTop s (.tup (a.map nat)) (.tup (b.map nat)) = some (decide (a = b)) := by
  show eqV (.tup (a.map nat)) (.tup (b.map nat)) = _
  rw [eqV_tup, eqVs_nat]

/-- `type(n) is not int or not 12 <= n < PARENT_LIMIT` -/
def outside (v : V) : Bool := match v with | .lit (.int n) => !(decide (12 ≤ n) && decide (n < 2147483648)) | _ => true

theorem any_outside (ns : List Nat) :
    (ns.map nat).any outside = ns.any fun n => !(decide (12 ≤ n) && decide (n < 2147483648)) := by
  rw [List.any_map]; rfl

def names_gen (C : Crypto) (k : Nat) (s : St) (ns : List Nat) :
    GenOf C .Core_fetchLocal 0 [] k s (ns.map nat) (fun v => boolV (outside v)) where
  tgt := .name n!"n"
  itr := .attr (.name n!"request") n!"names"
  elt := Core_fetchLocal_0_elt
  cx := Core_fetchLocal_0_around
  c := Core_fetchLocal_0_code
  same := Core_fetchLocal_0_same
  code := rfl
  sc := ⟨[dot0, n!"n"], [], [n!"self", n!"request", n!"ep"], Core_fetchLocal_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"n" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    by_cases h1 : 12 ≤ i <;> by_cases h2 : i < 2147483648 <;>
      simp only [bc, Core_fetchLocal_0_elt, ht, outside, h1, h2]

end BCRun
