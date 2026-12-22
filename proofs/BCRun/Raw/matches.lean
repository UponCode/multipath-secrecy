import BCRun.Args
import BCRun.Keys
import BCRun.Nested
import BCRun.Raw.agree

set_option autoImplicit false

/-! `controller.Controller._matches`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Batch Bytes KeyId)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem Mem.trans {s s1 s2 : St} {w w1 w2 : World} (a : Mem s w s1 w1) (b : Mem s1 w1 s2 w2) : Mem s w s2 w2 :=
  ⟨b.world.trans a.world, b.files.trans a.files, a.grow.trans b.grow⟩

def matches_sc : Scope := ⟨[n!"batch", n!"names", n!"request", n!"expected"], [n!"self"], [], Controller_matches_around.imports⟩

/-- `any(type(n) is not int for n in request.names)` -/
def matches_gen0 (C : Crypto) (k : Nat) (ns : List Nat) (s : St) :
    GenOf C .Controller_matches 0 [] k s (ns.map nat) (fun _ => boolV false) where
  tgt := .name n!"n"
  itr := .attr (.name n!"request") n!"names"
  elt := Controller_matches_0_elt
  cx := Controller_matches_0_around
  c := Controller_matches_0_code
  same := Controller_matches_0_same
  code := rfl
  sc := ⟨[dot0, n!"n"], [], [n!"batch", n!"names", n!"request", n!"expected", n!"self"], Controller_matches_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"n" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Controller_matches_0_elt, ht]

/-- `all(type(i) is str for i in batch.identifiers)` -/
def matches_gen2 (C : Crypto) (k : Nat) (is : List KeyId) (s : St) :
    GenOf C .Controller_matches 2 [] k s (is.map keyV) (fun _ => boolV true) where
  tgt := .name n!"i"
  itr := .attr (.name n!"batch") n!"identifiers"
  elt := Controller_matches_2_elt
  cx := Controller_matches_2_around
  c := Controller_matches_2_code
  same := Controller_matches_2_same
  code := rfl
  sc := ⟨[dot0, n!"i"], [], [n!"batch", n!"names", n!"request", n!"expected", n!"self"], Controller_matches_2_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"i" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Controller_matches_2_elt, ht, keyV, textV]

/-- `all(type(k) is bytes and len(k) == KEY_BYTES for k in batch.keys)` -/
def matches_gen3 (C : Crypto) (k : Nat) (ks : List Bytes) (s : St) :
    GenOf C .Controller_matches 3 [] k s (ks.map bytesV) (fun v => boolV (full v)) where
  tgt := .name n!"k"
  itr := .attr (.name n!"batch") n!"keys"
  elt := Controller_matches_3_elt
  cx := Controller_matches_3_around
  c := Controller_matches_3_code
  same := Controller_matches_3_same
  code := rfl
  sc := ⟨[dot0, n!"k"], [], [n!"batch", n!"names", n!"request", n!"expected", n!"self"], Controller_matches_3_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"k" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, Controller_matches_3_elt, ht, bytesV]

/-- The parts of an f-string for an identifier. -/
@[bc] theorem join_id (l n j : Nat) : joinV true 1 [.lit (.str (encB (hexText (labelBytes l)))), .lit (.str n!"-"),
    .lit (.str (encB (hexPad 8 n))), .lit (.str n!"-"), .lit (.str (encB (hexPad 2 j)))] = some (keyV (l, n, j)) := by
  have e : decB n!"-" = [45] := by decide
  have e1 : decB 1 = [] := by decide
  simp [joinV, textOf, textV, keyV, idText, dash, decB_encB, e, e1]

theorem any_never (vs : List V) : (vs.any fun _ => false) = false := by simp
theorem all_ever (vs : List V) : (vs.all fun _ => true) = true := by simp

/-- The identifiers of the wanted batch. `c` is the cell of `self`, `o` the controller object. -/
def matches_gen1 (C : Crypto) (k c o n l : Nat) (ns : List Nat) (s : St) (fs : List (Name × V)) (hc : c < s.next) (hk : c ≠ k)
    (ho : o < s.next) (hk' : o ≠ k)
    (h : s.cell c = some (.var (some (.obj (.ref o))))) (h1 : s.cell o = some (.inst .Controller fs))
    (hl : fs.lookup n!"_label" = some (labelV l)) :
    GenOf2 C .Controller_matches 1 [.obj (.ref c)] k n s (ns.map nat) (fun _ => (List.range 32).map nat)
      (fun v u => match v, u with | .lit (.int n), .lit (.int j) => keyV (l, n, j) | _, _ => noneV) where
  tgt := .name n!"n"
  itr := .name n!"names"
  tgt2 := .name n!"offset"
  itr2 := .call (.name n!"range") (.cons (.name n!"WIDTH") .nil) [] .nil
  elt := Controller_matches_1_elt
  cx := Controller_matches_1_around
  c := Controller_matches_1_code
  same := Controller_matches_1_same
  code := rfl
  sc := ⟨[dot0, n!"n", n!"offset"], [], [n!"batch", n!"names", n!"request", n!"expected", n!"self"], Controller_matches_1_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"self"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hn hj
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
    refine ⟨PyBC.Env.set L n!"n" (some (nat m)), ha.put (by decide) _, by simp only [bc], ?_, ?_⟩
    · simp only [bc, ht]
    · intro u hu L2 t2 a2 ht2 hj2
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      refine ⟨PyBC.Env.set L2 n!"offset" (some (nat j)), a2.set _, by simp only [bc], ?_⟩
      have e1 : L2 n!"self" = some (.obj (.ref c)) := (a2 _ (by decide)).trans (ha _ (by decide))
      have e2 : L2 n!"n" = some (nat m) := (a2 _ (by decide)).trans (by simp only [bc])
      have c1 : t2.cell c = some (.var (some (.obj (.ref o)))) := by
        rw [hj2 c (by omega), cell_alloc, ite_eq_right (by omega), hj c hc hk, h]
      have c2 : t2.cell o = some (.inst .Controller fs) := by
        rw [hj2 o (by omega), cell_alloc, ite_eq_right (by omega), hj o ho hk', h1]
      simp only [bc, Controller_matches_1_elt, ht2, e1, e2, c1, c2, hl]

/-- Is `batch` the wanted batch of the controller? -/
theorem raw_matches (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (c : CAdr) (m : Nat) (hc : Pc s w c m) (batch : Option Batch) (names : List Nat) :
    Ends q s.txns (Host.Controller.matches batch names) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ (x = true → ∃ b, batch = some b ∧ b.names = names) ∧ Mem s w s' w') (fun s' w' => Mem s w s' w')
      (call C (d + 2) .Controller_matches none y [.obj (.ref c.obj), optLocalV batch, .tup (names.map nat)] [] s) := by
  refine of_tree_shared Controller_matches_same C (d + 1) .Controller_matches none rfl y _ _ s matches_sc
    [n!"self", n!"batch", n!"names"] false 0 rfl rfl (by rfl) rfl rfl ?_
  have h1 := hc.obj
  have h2 := hc.obj_lt
  have n1 : c.obj ≠ s.next := by omega
  cases batch with
  | none =>
    ev [Controller_matches_src, Src.eval, Controller_matches_body, h, matches_sc, optLocalV]
    exact .ret rfl h hq (.pure _) ⟨rfl, by simp, by same_files⟩
  | some b =>
    ev [Controller_matches_src, Src.eval, Controller_matches_body, Controller_matches_0_gens, h, matches_sc, optLocalV, localV]
    search matches_gen0 C _ b.names _, (fun _ => false)
    rw [any_never]
    ev [h, h1, n1]
    simp only [Host.Controller.matches, tr]
    by_cases e1 : b.label = w.ctl.label
    rotate_left
    · go
      exact .ret rfl h hq (.pure _) ⟨rfl, by simp, by same_files⟩
    by_cases e2 : b.generation = w.ctl.depth
    rotate_left
    · go
      exact .ret rfl h hq (.pure _) ⟨rfl, by simp, by same_files⟩
    by_cases e3 : b.names = names
    rotate_left
    · go
      exact .ret rfl h hq (.pure _) ⟨rfl, by simp, by same_files⟩
    simp only [bc, h, e1, e2, e3, Controller_matches_1_gens]
    subst e3
    generalize hs1 : ((s.alloc (.var (some (.obj (.ref c.obj))))).alloc (.iter (b.names.map nat))).setCell (s.next + 1)
      (.iter (leftOver true (fun _ => false) (b.names.map nat))) = s1
    have k0 : s1.next = s.next + 2 := by subst hs1; rfl
    have k1 : s1.cell s.next = some (.var (some (.obj (.ref c.obj)))) := by subst hs1; simp only [bc]
    have k2 : s1.cell c.obj = some (.inst .Controller (ctFields w.ctl c)) := by subst hs1; simp only [bc, h1, n1]
    have live1 : s1.mode = .live := by subst hs1; exact h
    have g1 : Mem s w s1 w := by subst hs1; same_files
    have ne : ∀ i, i < s.next + 2 → i ≠ s1.next := fun i hi => by omega
    have G := matches_gen1 C s1.next s.next c.obj (b.names.length + 33) w.ctl.label b.names
      (s1.alloc (.iter (b.names.map nat))) (ctFields w.ctl c) (by show _ < s1.next + 1; omega) (ne _ (by omega))
      (by show _ < s1.next + 1; omega) (ne _ (by omega)) (by rw [cell_alloc, ite_eq_right (ne _ (by omega)), k1])
      (by rw [cell_alloc, ite_eq_right (ne _ (by omega)), k2]) (by simp only [bc])
    obtain ⟨t, g, p, po⟩ := collect2_gen G d live1 (cell_new _ _) (Nat.lt_succ_self _) (by simp only [List.length_map]; omega)
      (fun _ _ => by simp only [List.length_map, List.length_range]; omega)
    clear G
    rw [k0] at g
    rw [g]
    have ids : ((b.names.map nat).flatMap fun v => ((List.range 32).map nat).map (fun u =>
        match v, u with | .lit (.int n), .lit (.int j) => keyV (w.ctl.label, n, j) | _, _ => noneV)) =
        (Host.keyIds w.ctl.label b.names).map keyV := by
      simp only [Host.keyIds, List.map_flatMap, List.flatMap_map, List.map_map]; rfl
    rw [ids]
    have live2 : t.mode = .live := p.mode.trans live1
    have g2 : Mem s w t w := g1.trans ⟨rfl, p.world, by have := p.next; exact Nat.le_trans (Nat.le_succ _) this,
      fun i hi _ => (p.cells i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)).trans (by rw [cell_alloc, ite_eq_right (Nat.ne_of_lt hi)]),
      p.txns, po, by rw [p.saves]; exact List.suffix_rfl⟩
    have q2 : q → Quiet t.env := by rw [p.env, show (s1.alloc _).env = s.env by subst hs1; rfl]; exact hq
    have es : supply t.env = supply s.env := by rw [p.env]; subst hs1; rfl
    rw [← es]
    clear g p po ids k1 k2 g1 live1 k0 es ne hs1
    simp only [bc, live2, Controller_matches_2_gens]
    search matches_gen2 C _ b.identifiers _, (fun _ => true)
    rw [all_ever]
    simp only [bc, live2, Controller_matches_3_gens]
    by_cases e1 : b.identifiers = Host.keyIds w.ctl.label b.names
    rotate_left
    · go
      exact .ret rfl live2 q2 (.pure _) ⟨rfl, fun _ => ⟨b, rfl, rfl⟩, g2.trans (by same_files)⟩
    by_cases e2 : b.keys.length = (Host.keyIds w.ctl.label b.names).length
    rotate_left
    · go
      exact .ret rfl live2 q2 (.pure _) ⟨rfl, fun _ => ⟨b, rfl, rfl⟩, g2.trans (by same_files)⟩
    simp only [bc, e1, e2, live2]
    search matches_gen3 C _ b.keys _, full
    rw [all_full]
    simp only [bc]
    exact .ret rfl live2 q2 (.pure _) ⟨rfl, fun _ => ⟨b, rfl, rfl⟩, g2.trans (by same_files)⟩

end BCRun
