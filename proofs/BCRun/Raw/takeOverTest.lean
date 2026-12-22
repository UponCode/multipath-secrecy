import BCRun.Raw.takeOverParts
import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint.take_over`: the test of the decrypted block. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-! `Ascending`: the same statements as in `FetchParts`, which stands on the nested functions of `fetch_local`. -/
namespace Ascending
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
theorem distinct_names (ns : List Nat) : distinct [] (ns.map nat) = some ((dedupN [] ns).map nat) := distinct_nat ns []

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

/-- `sorted(set(names)) == names` is the order `<` between all of them. -/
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
end Ascending

/-- The condition of `take_over` on the decrypted block. -/
def takeOver_cond : Expr :=
  (.boolop true (.cons (.compare (.subscript (.name n!"text") (.slice .absent (.name n!"head"))) [.ne] (.cons (.name n!"CONTROL_PREFIX") .nil)) (.cons (.compare (.subscript (.name n!"text") (.name n!"head")) [.ne] (.cons (.name n!"CONTROL_VERSION") .nil)) (.cons (.compare (.subscript (.name n!"text") (.binop .add (.name n!"head") (.const (.int 1)))) [.ne] (.cons (.name n!"PURPOSE_TICKET") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 0))) [.ne] (.cons (.subscript (.name n!"ROLLOVER_CODES") (.attr (.attr (.name n!"self") n!"profile") n!"name")) .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 1))) [.ne] (.cons (.subscript (.name n!"ROLE_CODES") (.name n!"other")) .nil)) (.cons (.compare (.subscript (.name n!"fields") (.slice (.const (.int 2)) (.const (.int 10)))) [.ne] (.cons (.attr (.name n!"self") n!"session") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.slice (.const (.int 10)) (.const (.int 18)))) [.ne] (.cons (.name n!"label") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 18))) [.ne] (.cons (.name n!"count") .nil)) (.cons (.call (.name n!"any") (.cons (.subscript (.name n!"fields") (.slice (.binop .add (.const (.int 19)) (.binop .mult (.const (.int 4)) (.name n!"count"))) .absent)) .nil) [] .nil) (.cons (.compare (.name n!"names") [.ne] (.cons (.call (.name n!"sorted") (.cons (.call (.name n!"set") (.cons (.name n!"names") .nil) [] .nil) .nil) [] .nil) .nil)) (.cons (.call (.name n!"any") (.cons (.genexp 1 Endpoint_takeOver_1_elt Endpoint_takeOver_1_gens) .nil) [] .nil) .nil))))))))))))

theorem val_atSum (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St) (e i j : Expr) (o : BinOp) :
    (evalE O n sc (.subscript e (.binop o i j))).val L cur s = thenE ((evalE O n sc e).val L cur s) fun a s =>
      thenE ((evalE O n sc (.binop o i j)).val L cur s) fun i s => some (O.opc .subscr [a, i] cur s) :=
  val_subscript _ _ _ _ _ _ _ _ (by simp)
theorem val_atAttr (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St) (e i : Expr) (x : Name) :
    (evalE O n sc (.subscript e (.attr i x))).val L cur s = thenE ((evalE O n sc e).val L cur s) fun a s =>
      thenE ((evalE O n sc (.attr i x)).val L cur s) fun i s => some (O.opc .subscr [a, i] cur s) :=
  val_subscript _ _ _ _ _ _ _ _ (by simp)

/-- The machine has evaluated a test to `out`, the translation of the test is `t`. New memory may have been used. -/
def Verdict (s : St) (out : Option (Except V Bool × St)) (t : HM Bool) : Prop :=
  ∃ b s', out = some (.ok b, s') ∧ t = pure b ∧ Grow [] s s' ∧ s'.world = s.world ∧ s'.env = s.env ∧ s'.mode = .live

theorem Verdict.stop {s : St} (h : s.mode = .live) {t : HM Bool} (ht : t = pure true) :
    Verdict s (some (.ok true, s)) t := ⟨true, s, rfl, ht, .refl _ _, rfl, rfl, h⟩
theorem orTest_true (t : HM Bool) : Host.orTest (pure true) t = pure true := rfl
theorem orTest_false (t : HM Bool) : Host.orTest (pure false) t = t := rfl

theorem truth_each (s : St) : ∀ b : Bytes,
    (b.map fun x => (Val.lit (.int x.toNat) : V)).mapM (truthV s) = some (b.map fun x => decide ¬x = 0)
  | [] => rfl
  | x :: b => by
    have e : truthV s (.lit (.int x.toNat)) = some (decide ¬x = 0) := by
      have : (x = 0) = (x.toNat = 0) := propext ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.mp h⟩
      simp only [bc, truthV, this]
    rw [List.map_cons, List.mapM_cons, e, truth_each s b]; rfl

local macro "at_" : tactic => `(tactic|
  simp only [bc, *, val_atSum, val_atAttr, List.getElem?_map, List.getElem?_drop, Option.map_some, Nat.reduceAdd, Nat.reduceMul, Nat.reduceBEq, Nat.add_zero, Nat.zero_add, not_false_eq_true,
    not_true_eq_false, decide_true, decide_false, Bool.not_false, Bool.not_true, reduceIte, Host.roleCode])

theorem ticket_test (C : Crypto) (d : Nat) (y : Yield) (s : St) (r : Ref) (h : Host.Handle) (a : Adr) (c k : Nat)
    (hs : s.mode = .live) (hc : s.cell c = some (.var (some (.obj (.ref a.obj)))))
    (ho : s.cell a.obj = some (.inst .Store (epFields r h a))) (hr : h.role = .bob) (new : Nat) (text : Bytes)
    (names : List Nat) (hk : s.cell k = some (.list (names.map nat))) (lc : c < s.next) (lk : k < s.next) (lo : a.obj < s.next)
    (long : text.length = 1024) (small : h.label < 18446744073709551616) (small2 : new < 18446744073709551616)
    (L : PyBC.Env Obj) (b0 : L n!"self" = some (.obj (.ref c))) (b1 : L n!"text" = some (bytesV text))
    (b2 : L n!"head" = some (nat 6)) (b3 : L n!"fields" = some (bytesV (text.drop 8))) (b4 : L n!"other" = some (strV n!"alice"))
    (b5 : L n!"label" = some (labelV new)) (b6 : L n!"count" = some (nat 3)) (b7 : L n!"names" = some (.obj (.ref k))) :
    Verdict s ((evalE (prims C (call C (d + 4)) .Endpoint_takeOver y) 6 takeOver_sc takeOver_cond).cond L none s)
      (Host.ticketTest .bob .alice h.label new 3 names text) := by
  have at' : ∀ i, i < 1024 → ∃ x, text[i]? = some x := fun i hi => ⟨text[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x6, h6⟩ := at' 6 (by omega)
  obtain ⟨x7, h7⟩ := at' 7 (by omega)
  obtain ⟨x8, h8⟩ := at' 8 (by omega)
  obtain ⟨x9, h9⟩ := at' 9 (by omega)
  obtain ⟨x26, h26⟩ := at' 26 (by omega)
  clear at'
  have p0 : ∀ x : Bytes, (encB x = 362027847734348) = (x = [73, 67, 45, 67, 84, 76]) := fun x => by
    rw [show 362027847734348 = encB [73, 67, 45, 67, 84, 76] from rfl, encB_eq]
  unfold takeOver_cond Host.ticketTest Host.byteAt
  ev [h6, h7, h8, h9, h26]
  simp only [tr]
  go
  have t0 : Host.slice text 0 6 = text.take 6 := by simp only [Host.slice, List.drop_zero, Nat.sub_zero]
  rw [t0]
  by_cases c0 : text.take 6 = [73, 67, 45, 67, 84, 76]
  rotate_left
  · go
    exact .stop hs (by simp only [orTest_true])
  simp only [c0, not_true_eq_false, decide_false, orTest_false]
  by_cases c1 : x6.toNat = 2
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c1, not_true_eq_false, decide_false, orTest_false]
  at_
  by_cases c2 : x7.toNat = 5
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c2, not_true_eq_false, decide_false, orTest_false]
  at_
  by_cases c3 : x8.toNat = 6
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c3, not_true_eq_false, decide_false, orTest_false]
  at_
  by_cases c4 : x9.toNat = 1
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c4, not_true_eq_false, decide_false, orTest_false]
  have u5 : Host.slice (text.drop 8) 2 10 = Host.slice text 10 18 := by simp only [Host.slice, List.drop_drop]
  have v5 : labelBytes h.label = Host.long h.label := ite_eq_left small
  at_
  by_cases c5 : Host.slice text 10 18 = Host.long h.label
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c5, not_true_eq_false, decide_false, orTest_false]
  have u6 : Host.slice (text.drop 8) 10 18 = Host.slice text 18 26 := by simp only [Host.slice, List.drop_drop]
  have v6 : labelBytes new = Host.long new := ite_eq_left small2
  at_
  by_cases c6 : Host.slice text 18 26 = Host.long new
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c6, not_true_eq_false, decide_false, orTest_false]
  at_
  by_cases c7 : x26.toNat = 3
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [c7, not_true_eq_false, decide_false, orTest_false]
  at_
  have u8 : (text.drop 8).drop 31 = text.drop 39 := by simp only [List.drop_drop]
  at_
  have u9 := truth_each s (text.drop 39)
  simp only [u9, List.any_map, Function.comp_def, id_eq]
  cases c8 : (text.drop 39).any fun x => decide ¬x = 0
  rotate_left
  · at_
    exact .stop hs (by simp only [orTest_true])
  simp only [orTest_false]
  at_
  simp only [Ascending.distinct_names]
  at_
  simp only [Option.bind_some, natsOf_map, Option.map_some]
  have k1 : k ≠ s.next + 1 := by omega
  have k2 : k ≠ s.next := by omega
  go
  simp only [Ascending.eqVs_nat]
  have srt := Ascending.sorted_names names
  have g1 := ((Grow.refl [] s).alloc (.set ((Ascending.dedupN [] names).map nat))).alloc
    (.list (((Ascending.dedupN [] names).mergeSort fun a b => decide (a ≤ b)).map nat))
  by_cases c9 : names.Pairwise (· < ·)
  rotate_left
  · have ne : ¬names = (Ascending.dedupN [] names).mergeSort fun a b => decide (a ≤ b) := fun e => c9 (srt.mp e.symm)
    simp only [ne, c9]
    at_
    exact ⟨true, _, rfl, by simp only [orTest_true], g1, rfl, rfl, hs⟩
  have eq : names = (Ascending.dedupN [] names).mergeSort fun a b => decide (a ≤ b) := (srt.mpr c9).symm
  generalize (Ascending.dedupN [] names).mergeSort (fun a b => decide (a ≤ b)) = xs at *
  subst eq
  simp only [c9, decide_true, Bool.not_true, orTest_false]
  go
  ev [Endpoint_takeOver_1_gens]
  go
  obtain ⟨m, hm⟩ := any_list (C := C) (takeOver_gen1 C (s.next + 1 + 1) c (((s.alloc (.set ((Ascending.dedupN [] names).map nat))).alloc
    (.list (names.map nat))).alloc (.iterList k 0)) (r := r) (h := h) (a := a) (by omega) (by omega) (by
      have : c ≠ s.next + 1 + 1 := by omega
      have : c ≠ s.next + 1 := by omega
      have : c ≠ s.next := by omega
      go) (by
      have : a.obj ≠ s.next + 1 + 1 := by omega
      have : a.obj ≠ s.next + 1 := by omega
      have : a.obj ≠ s.next := by omega
      go) hr names) (d + 3) (fun _ => false) hs (j := k) (by omega) (by
      have : k ≠ s.next + 1 + 1 := by omega
      go) (by go) fun _ _ _ _ => rfl
  rw [hm]
  exact ⟨names.any fun _ => false, _, by rw [List.any_map]; rfl, rfl, (g1.alloc _).setCell _ _ (.inl (by omega)), rfl, rfl, hs⟩

end BCRun
