import BCRun.Mark
import BCRun.Reads
import BCRun.Comp
import BCRun.Cells
import BCRun.Loose3
import BCRun.Raw.live
import BCRun.Raw.children
import BCRun.Raw.wireId
import BCRun.Raw.takeMask
import BCRun.Raw.spendStart
import BCRun.Raw.fromRaw

set_option autoImplicit false

/-! `Endpoint.start`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def start_sc : Scope := ⟨[n!"self", n!"name", n!"random_bytes", n!"size", n!"pad", n!"cur", n!"count", n!"wide",
  n!"width", n!"sample", n!"raw", n!"shares", n!"last", n!"share", n!"tag", n!"start", n!"parts", n!"rest", n!"part",
  n!"frames", n!"material"], [n!"prefix"], [], Endpoint_start_around.imports⟩

open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host in
/-- What the step of `start` does after the stream attempt is recorded: draw the round, split it, keep the frames. -/
def startRest (C : Crypto) (r : Ref) (name : Nat) (pad lead : Bytes) : HM (Option (List Bytes) ⊕ List Bytes × Material) := do
  let size := 1088
  let (count, wide) := (2, 16)
  let width := 2192
  let sample ← coin
  if (decide (sample.length ≠ width)) then do
    raise
  else do
    let raw := (slice sample 0 size)
    let shares := (List.map (fun index => (slice sample (index * size) ((index + 1) * size))) (List.range' 1 (count - 1)))
    let last := raw
    let last ← each (fun last share => do
        let last ← xorB last share
        pure last
      ) last shares
    let shares := shares ++ [last]
    let tag ← Endpoint.roundTag C r pad raw
    let start := (count * size)
    let parts := (List.map (fun index => (slice sample (start + (index * wide)) (start + ((index + 1) * wide)))) (List.range (count - 1)))
    let rest := tag
    let rest ← each (fun rest part => do
        let rest ← xorB rest part
        pure rest
      ) rest parts
    let parts := parts ++ [rest]
    let frames := (((List.map (fun (share, part) => (lead ++ share ++ part)) (List.zip shares parts))))
    let material ← fromRaw raw 1024 wide
    let () ← (if (decide (name < 12)) then do
        let _ ← Sql.addRecoveryPair r name frames
        pure ()
      else do
        pure ())
    pure (Sum.inr (frames, material))

theorem start_eq (C : Crypto) (r : Ref) (name : Nat) : Host.Endpoint.start C r name = (do
    let t2 ← Host.attr r Host.Handle.role
    if decide (t2 ≠ Host.Role.alice) then Host.raise else do
      let _ ← Host.Endpoint.live r
      let _ ← Host.children name
      let lead ← Host.wireId name
      let t6 ← Host.Endpoint.step r (do
        let pad ← Host.Endpoint.takeMask r name
        match pad with
        | none => pure (Sum.inl none)
        | some pad => do
          let _ ← Host.Endpoint.spendStart r
          let cur ← Host.Sql.guarded r (fun d => decide (d.outstanding = 0)) fun d => {d with outstanding := name}
          if decide (cur ≠ 1) then Host.raise else startRest C r name pad lead)
      match t6 with
      | .inl v => pure v
      | .inr (frames, material) => do
        Host.setAttr r fun h => {h with pending := Host.dictSet h.pending name material}
        pure (some frames)) := by
  unfold Host.Endpoint.start startRest
  rfl

theorem no_coin {q : Prop} {w : World} {e : HEnv} (h : e.coins = []) :
    Runs q Host.coin w (supply e) .raised w (supply e) := by
  unfold supply; rw [h]; exact Runs.no_coin
theorem one_coin {q : Prop} {w : World} {e : HEnv} {c : Bytes} {cs : List Bytes} (h : e.coins = c :: cs) :
    Runs q Host.coin w (supply e) (.ok c) w (supply {e with coins := cs}) := by
  unfold supply; rw [h]; exact Runs.coin

theorem start_cells : start_sc.cell = [n!"prefix"] := rfl

/-- The element of `tuple(prefix + share + part for share, part in zip(shares, parts))`. -/
def framed (lead : Bytes) (v : V) : V :=
  match v with
  | .tup [.lit (.bytes a), .lit (.bytes b)] => bytesV (lead ++ decB a ++ decB b)
  | _ => noneV

theorem framed_pair (lead a b : Bytes) : framed lead (.tup [bytesV a, bytesV b]) = bytesV (lead ++ a ++ b) := by
  simp only [framed, bytesV, decB_encB]

def start_gen (C : Crypto) (k c : Nat) (lead : Bytes) (s : St) (hc : c ≠ k)
    (h : s.cell c = some (.var (some (bytesV lead)))) (ps : List (Bytes × Bytes)) :
    GenOf C .Endpoint_start 0 [.obj (.ref c)] k s (ps.map fun p => .tup [bytesV p.1, bytesV p.2]) (framed lead) where
  tgt := (.tuple (.cons (.name n!"share") (.cons (.name n!"part") .nil)))
  itr := (.call (.name n!"zip") (.cons (.name n!"shares") (.cons (.name n!"parts") .nil)) [] .nil)
  elt := Endpoint_start_0_elt
  cx := Endpoint_start_0_around
  c := Endpoint_start_0_code
  same := Endpoint_start_0_same
  code := rfl
  sc := ⟨[dot0, n!"share", n!"part"], [], [n!"self", n!"name", n!"random_bytes", n!"size", n!"pad",
    n!"cur", n!"count", n!"wide", n!"width", n!"sample", n!"raw", n!"shares", n!"last", n!"tag", n!"start", n!"parts",
    n!"rest", n!"frames", n!"material", n!"prefix"], Endpoint_start_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"prefix"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"prefix" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (bytesV lead))) := by rw [hj c hc, h]
    refine ⟨PyBC.Env.set (PyBC.Env.set L n!"share" (some (bytesV p.1))) n!"part" (some (bytesV p.2)),
      ?_, by simp only [bc], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide)), env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_start_0_elt, ht, hL, hx]
    exact congrArg (fun x => some (Except.ok x, t)) (framed_pair lead p.1 p.2).symm

/-- `kvs[i] = v` for a dictionary whose keys are numbers. -/
theorem dictPut_nat (i : Nat) (v : V) : ∀ kvs : List (V × V), (∀ e ∈ kvs, ∃ i : Nat, e.1 = nat i) →
    ∃ kvs', dictPut (nat i) v kvs = some kvs' ∧ kvs' ≠ [] ∧ (∀ e ∈ kvs', ∃ i : Nat, e.1 = nat i) ∧
      ∀ j, dictFind (nat j) kvs' = if j = i then some (some v) else dictFind (nat j) kvs
  | [], _ => ⟨[(nat i, v)], rfl, by simp, fun e he => by rw [List.mem_singleton.mp he]; exact ⟨i, rfl⟩, fun j => by
      unfold dictFind; rw [eqV_nat]
      by_cases h : j = i
      · rw [ite_eq_left h, decide_eq_true h]
      · rw [ite_eq_right h, decide_eq_false h]; rfl⟩
  | (k, x) :: kvs, h => by
    obtain ⟨m, hm⟩ := h (k, x) List.mem_cons_self
    obtain ⟨kvs', h1, _, h3, h4⟩ := dictPut_nat i v kvs fun e he => h e (List.mem_cons_of_mem _ he)
    dsimp only at hm
    subst hm
    unfold dictPut
    rw [eqV_nat]
    by_cases a : i = m
    · subst a
      rw [decide_eq_true rfl]
      refine ⟨_, rfl, by simp, ?_, fun j => ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · rw [he]; exact ⟨i, rfl⟩
        · exact h e (List.mem_cons_of_mem _ he)
      · unfold dictFind; rw [eqV_nat]
        by_cases b : j = i
        · rw [ite_eq_left b, decide_eq_true b]
        · rw [ite_eq_right b, decide_eq_false b]
    · rw [decide_eq_false a, h1]
      refine ⟨_, rfl, by simp, ?_, fun j => ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · rw [he]; exact ⟨m, rfl⟩
        · exact h3 e he
      · unfold dictFind; rw [eqV_nat]
        by_cases b : j = m
        · rw [decide_eq_true b, ite_eq_right (fun e => a (e.symm.trans b))]
        · rw [decide_eq_false b]; exact h4 j

theorem dictGet_set {β : Type} (p : List (Nat × β)) (i j : Nat) (x : β) :
    Host.dictGet (Host.dictSet p i x) j = if j = i then some x else Host.dictGet p j := by
  have h := dictGet_pop p i j
  unfold Host.dictGet Host.dictPop at h
  unfold Host.dictGet Host.dictSet
  rw [List.find?_cons]
  by_cases a : j = i
  · subst a; simp
  · rw [ite_eq_right a] at h ⊢
    have : decide (i = j) = false := decide_eq_false fun e => a e.symm
    simp only [this]
    exact h

/-- `pending[i] = material` on both sides. -/
theorem Pending.put {kvs : List (V × V)} {p : List (Nat × Host.Material)} (h : Pending kvs p) (i : Nat) (m : Host.Material) :
    ∃ kvs', dictPut (nat i) (materialV m) kvs = some kvs' ∧ Pending kvs' (Host.dictSet p i m) := by
  obtain ⟨kvs', h1, h2, h3, h4⟩ := dictPut_nat i (materialV m) kvs h.keys
  refine ⟨kvs', h1, ⟨fun j => ?_, ⟨fun e => absurd e h2, fun e => by cases e⟩, h3⟩⟩
  rw [h4, dictGet_set]
  by_cases a : j = i
  · rw [ite_eq_left a, ite_eq_left a]; rfl
  · rw [ite_eq_right a, ite_eq_right a]; exact h.find j

set_option maxHeartbeats 2000000 in
/-- `self.start(name)`: Alice draws a round and keeps its material. -/
theorem raw_start (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) (hs : q → (w.handle r).startCap < 9223372036854775808) (name : Nat) :
    Ends q s.txns (Host.Endpoint.start C r name) w (supply s.env)
      (fun x v s' w' => v = roundV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Endpoint_start none y [.obj (.ref a.obj), nat name, .obj (.hlp .tokenBytes)] [] s) := by
  refine of_tree_shared Endpoint_start_same C (d+2) .Endpoint_start none rfl y _ _ s start_sc
    [n!"self", n!"name", n!"random_bytes"] false 3 rfl rfl (by rfl) rfl rfl ?_
  parts e
  ev [Endpoint_start_src, Src.eval, Endpoint_start_body, h, e.obj, start_cells]
  rw [start_eq]
  simp only [tr]
  by_cases hr : (w.handle r).role = .alice
  rotate_left
  · go
    raises .raise, (by posts f)
  go
  here s0 hs0
  have k0 : Rest q (supply s.env) 0 r a n s w s0 w := by subst hs0; exact ⟨h, hq, rfl, by posts f⟩
  have hv : s0.cell s.next = some (.var none) := by subst hs0; go; rfl
  have ho : s.next ∉ a.own := by simp [Adr.own]; omega
  have hd : s.next ≠ a.db := fun h => ho (by simp [Adr.own, h])
  have hv' : s.next < s0.next := by subst hs0; go; omega
  clear hs0
  proceed k0
  have hq1 : ∀ x ∈ a.own, x ≠ s.next := fun x hx e => ho (e ▸ hx)
  callee raw_liveSame q C d _ s0 w r a n2 m2 q2 f2 e2 hl
  rintro _ _ _ _ h1 q1 ⟨rfl, hs, hw⟩
  same hs hw
  go
  callee raw_children q C (d + 1) _ s0 w m2 q2 name
  rintro _ _ _ _ h1 q1 ⟨⟨rfl, rfl, hn1, hn2⟩, hs, hw⟩
  same hs hw
  go
  callee raw_wireId q C (d + 1) _ s0 w m2 q2 name
  rintro _ _ lead _ h1 q1 ⟨rfl, hs, hw⟩
  same hs hw
  go
  here s1 hs1
  have k1 : Rest q (supply s.env) 0 r a n s w s1 w := by
    subst hs1; exact ⟨m2, q2, u2, p2.setCell _ _ (Nat.le_refl _) ho⟩
  have hv1 : s1.cell s.next = some (.var (some (bytesV lead))) := by subst hs1; go
  have hn3 : s.next < s1.next := by subst hs1; exact hv'
  clear hs1 hv hv'
  depart
  proceed k1
  rw [← u2]
  have hm1 : q → (w.handle r).mark + 1 < 9223372036854775808 := hm
  piece step_with (K := fun x fl L _ _ => (x = .inl none ∧ fl = .ret noneV) ∨
    ∃ frames m, x = .inr (frames, m) ∧ fl = .go ∧ L n!"frames" = some (roundV (some frames)) ∧
      L n!"material" = some (materialV m) ∧ L n!"self" = some (.obj (.ref a.obj)) ∧ L n!"name" = some (nat name))
    m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) hm1 (by go) ?_
  · intro x s3 z st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f2 z
    have hv3 : s3.cell s.next = some (.var (some (bytesV lead))) := by
      rw [st.cells _ hn3]; exact hv1
    have hn4 : s.next < s3.next := Nat.lt_of_lt_of_le hn3 st.next
    clear st m2 q2 u2 f2 e2 p2 ln2 k1
    clear hv1 hn3 h1 q1 fs2 eo2 ec2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
    obtain ⟨n0, hn0⟩ : ∃ n0, n0 = n2 := ⟨_, rfl⟩
    subst hn0
    parts e3
    go
    calleeL raw_takeMaskMore q C (d + 1) _ s3 w r a n0 h3 q3 f3 e3 name (by omega)
    rintro _ s4 pad w4 h4 q4 ⟨rfl, p4, o4, same4, none4⟩ _
    have hv4 : s4.cell s.next = some (.var (some (bytesV lead))) := (p4.grow.cells _ hn4 ho).trans hv3
    have hn5 : s.next < s4.next := Nat.lt_of_lt_of_le hn4 p4.grow.next
    rcases pad with _ | pad
    · obtain ⟨hw4, hc4⟩ := none4 rfl
      ev [optB]
      exact Ends.returns h4 q4 (.pure _) ⟨⟨p4, fun _ _ => hc4.trans e3.conn⟩, .inl ⟨rfl, rfl⟩⟩
    clear none4 hv3 hn4
    have hs4 : q → (w4.handle r).startCap < 9223372036854775808 := by rw [same4]; exact hs
    have k4 : Rest q (supply s4.env) 0 r a n0 s3 w s4 w4 := ⟨h4, q4, rfl, p4⟩
    generalize supply s4.env = u4 at k4 ⊢
    clear h4 q4 p4 same4
    proceed k4
    simp only [optB]
    go
    calleeL raw_spendStartMore q C (d + 1) _ s4 w4 r a _ m2 q2 f2 e2 hs4
    rintro _ s5 ⟨⟩ w5 h5 q5 ⟨rfl, p5, o5⟩ _
    have hv5 : s5.cell s.next = some (.var (some (bytesV lead))) := (p5.grow.cells _ hn5 ho).trans hv4
    have hn6 : s.next < s5.next := Nat.lt_of_lt_of_le hn5 p5.grow.next
    have o6 := o4.trans o5
    have k5 : Rest q (supply s5.env) 0 r a n0 s3 w s5 w5 := .call p2 e2 h5 q5 rfl p5 (Nat.le_refl _)
    generalize supply s5.env = u5 at k5 ⊢
    clear h5 q5 p5 o4 o5 hv4 hn5 hs4
    depart
    proceed k5
    go
    op e6
    rcases hx5 : s5.world.store r with _ | x5
    · go
      raises (.bind_raised (.fails (by val [fs2, hx5]))), (by posts f2)
    by_cases hz : x5.dev.outstanding = 0
    rotate_left
    · go
      raises (.bind (.done (by val [fs2, hx5, hz])) .raise), (by posts (f2.putSame hx5))
    have ne : ∀ x' : Host.Store, x'.dev.outstanding = name → some x' ≠ s3.world.store r := by
      intro x' h' h0
      obtain ⟨x0, h1, h2⟩ := o6 x5 hx5
      rw [h1] at h0; injection h0 with h0; subst h0
      omega
    tr1 [fs2, hx5, hz]
    go
    here s6 hs6
    there w6 hw6
    obtain ⟨x6, k6, h6⟩ : ∃ x6, Stop q u5 0 r a n0 s3 w s6 w6 (n2 + 1) x6 ∧ x6.dev.outstanding = name := by
      subst hs6 hw6
      exact ⟨{x5 with dev := {x5.dev with outstanding := name}},
        ⟨m2, by assumption, by left, by posts f2.putStore, by go, by val []⟩, rfl⟩
    replace ne : ∀ x' : Host.Store, x'.dev.outstanding = x6.dev.outstanding → some x' ≠ s3.world.store r :=
      fun x' h' => ne x' (h'.trans h6)
    clear h6
    have hv6 : s6.cell s.next = some (.var (some (bytesV lead))) := by
      have := Nat.ne_of_lt hn6
      subst hs6; go
    have hn7 : s.next < s6.next := by subst hs6; go; omega
    have he6 : e6 = s6.env := by subst hs6; go
    rw [he6]
    clear hs6 hw6 hx5 hz o6 hv5 hn6 he6
    depart
    simp only [startRest, tr]
    rw [← k6.env]
    rcases hc : s6.env.coins with _ | ⟨sample, cs⟩
    · resume k6
      go
      raises (.bind_raised (by rw [← u2]; exact no_coin hc)), (by posts f2)
    refine Done.stepL (one_coin hc) ?_
    by_cases hl : sample.length = 2192
    rotate_left
    · resume k6
      go
      raises .raise, (by posts f2)
    have g1 : List.range' 1 (2 - 1) = [1] := rfl
    have g2 : List.range (2 - 1) = [0] := rfl
    have l0 : (Host.slice sample 0 1088).length = 1088 := by simp [Host.slice, hl]
    have l1 : (Host.slice sample 1088 2176).length = 1088 := by simp [Host.slice, hl]
    have l2 : (Host.slice sample 2176 2192).length = 16 := by simp [Host.slice, hl]
    simp only [hl, tr, g1, g2, List.map_cons, List.map_nil, Host.each, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, Nat.reduceMul, Nat.reduceAdd, Host.xorB, l0, l1, l2, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul]
    here s7 hs7
    have k7 : Stop q (supply s7.env) 0 r a n0 s3 w s7 w6 (n2 + 1) x6 := by
      obtain ⟨m, k, u, p, c, x⟩ := k6
      subst hs7
      exact ⟨m, by calm, rfl, p.setEnv _, c, x⟩
    have hv7 : s7.cell s.next = some (.var (some (bytesV lead))) := by subst hs7; exact hv6
    have hn8 : s.next < s7.next := by subst hs7; exact hn7
    rw [show supply _ = supply s7.env from by rw [← hs7]; rfl]
    generalize supply s7.env = u7 at k7 ⊢
    clear hs7 k6 hv6 hn7 hc
    vars L7 hL
    have a1 : L7 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc]
    have a2 : L7 n!"name" = some (nat name) := by subst hL; simp only [bc]
    have a3 : L7 n!"prefix" = some (.obj (.ref s.next)) := by subst hL; simp only [bc]
    have a4 : L7 n!"pad" = some (bytesV pad) := by subst hL; simp only [bc]
    have a5 : L7 n!"size" = some (nat 1088) := by subst hL; simp only [bc]
    have a6 : L7 n!"count" = some (nat 2) := by subst hL; simp only [bc]
    have a7 : L7 n!"wide" = some (nat 16) := by subst hL; simp only [bc]
    have a8 : L7 n!"width" = some (nat 2192) := by subst hL; simp only [bc]
    clear hL
    resume k7
    simp only [Host.Endpoint.roundTag, tr, l0]
    go
    by_cases lp : pad.length = 16
    rotate_left
    · go
      raises .raise, (by posts f2)
    simp only [lp, ite_true]
    here s8 hs8
    vars L8 hL
    have hi8 : s7.next + 1 < s8.next := by subst hs8; go; omega
    have hc8 : s8.cell (s7.next + 1) = some (.list [bytesV (Host.slice sample 1088 2176),
        bytesV (Host.xorBytes (Host.slice sample 0 1088) (Host.slice sample 1088 2176))]) := by subst hs8; go
    have hv8 : s8.cell s.next = some (.var (some (bytesV lead))) := by
      have := Nat.ne_of_lt hn8
      subst hs8; go
    have hn9 : s.next < s8.next := by omega
    have k8 : Stop q u7 0 r a n0 s3 w s8 w6 (n2 + 1) x6 := by
      subst hs8
      exact ⟨m2, by calm, by left, by posts f2, by go, by go⟩
    have b1 : L8 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc, a1]
    have b2 : L8 n!"name" = some (nat name) := by subst hL; simp only [bc, a2]
    have b3 : L8 n!"prefix" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, a3]
    have b5 : L8 n!"size" = some (nat 1088) := by subst hL; simp only [bc, a5]
    have b6 : L8 n!"count" = some (nat 2) := by subst hL; simp only [bc, a6]
    have b7 : L8 n!"wide" = some (nat 16) := by subst hL; simp only [bc, a7]
    have b8 : L8 n!"sample" = some (bytesV sample) := by subst hL; simp only [bc]
    have b9 : L8 n!"raw" = some (bytesV (Host.slice sample 0 1088)) := by subst hL; simp only [bc]
    have b10 : L8 n!"shares" = some (.obj (.ref (s7.next + 1))) := by subst hL; simp only [bc]
    clear hL hs8 a1 a2 a3 a4 a5 a6 a7 a8 hv7 hn8
    generalize C.roundTag (w6.handle r).roundKey pad (Host.slice sample 0 1088) = tag at *
    leave
    resume k8
    have two : intV (((2 : Nat) : Int) - ((1 : Nat) : Int)) = nat 1 := rfl
    simp only [l0, ite_true]
    by_cases lt : tag.length = 16
    rotate_left
    · go
      raises .raise, (by posts f2)
    go
    here s9 hs9
    vars L9 hL
    have hp9 : s9.cell (s8.next + 1) = some (.list [bytesV (Host.slice sample 2176 2192),
        bytesV (Host.xorBytes tag (Host.slice sample 2176 2192))]) := by subst hs9; go
    have hc9 : s9.cell (s7.next + 1) = some (.list [bytesV (Host.slice sample 1088 2176),
        bytesV (Host.xorBytes (Host.slice sample 0 1088) (Host.slice sample 1088 2176))]) := by
      have := Nat.ne_of_lt hi8
      subst hs9; go
    have hv9 : s9.cell s.next = some (.var (some (bytesV lead))) := by
      have := Nat.ne_of_lt hn9
      subst hs9; go
    have hn10 : s.next < s9.next := by subst hs9; go; omega
    have k9 : Stop q u7 0 r a n0 s3 w s9 w6 (n2 + 1) x6 := by
      subst hs9
      exact ⟨m2, by calm, by left, by posts f2, by go, by go⟩
    have c1 : L9 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc, b1]
    have c2 : L9 n!"name" = some (nat name) := by subst hL; simp only [bc, b2]
    have c3 : L9 n!"prefix" = some (.obj (.ref s.next)) := by subst hL; simp only [bc, b3]
    have c7 : L9 n!"wide" = some (nat 16) := by subst hL; simp only [bc, b7]
    have c9 : L9 n!"raw" = some (bytesV (Host.slice sample 0 1088)) := by subst hL; simp only [bc, b9]
    have c10 : L9 n!"shares" = some (.obj (.ref (s7.next + 1))) := by subst hL; simp only [bc, b10]
    have c11 : L9 n!"parts" = some (.obj (.ref (s8.next + 1))) := by subst hL; simp only [bc]
    clear hL hs9 b1 b2 b3 b5 b6 b7 b8 b9 b10 hv8 hc8 hn9
    leave
    resume k9
    ev [Endpoint_start_0_gens]
    go
    rw [collect_gen (start_gen C s9.next s.next lead _ (Nat.ne_of_lt hn10) (by have := Nat.ne_of_lt hn10; go)
      [(Host.slice sample 1088 2176, Host.slice sample 2176 2192),
        (Host.xorBytes (Host.slice sample 0 1088) (Host.slice sample 1088 2176),
          Host.xorBytes tag (Host.slice sample 2176 2192))]) (d + 1) (by exact m2) (by exact cell_new _ _)]
    simp only [List.map_cons, List.map_nil, framed_pair]
    generalize lead ++ Host.slice sample 1088 2176 ++ Host.slice sample 2176 2192 = fx
    generalize lead ++ Host.xorBytes (Host.slice sample 0 1088) (Host.slice sample 1088 2176) ++
      Host.xorBytes tag (Host.slice sample 2176 2192) = fy
    go
    here s10 hs10
    vars L10 hL
    have k10 : Stop q u7 0 r a n0 s3 w s10 w6 (n2 + 1) x6 := by
      subst hs10
      exact ⟨m2, by calm, by left, by posts f2, by go, by go⟩
    have d1 : L10 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc, c1]
    have d2 : L10 n!"name" = some (nat name) := by subst hL; simp only [bc, c2]
    have d3 : L10 n!"frames" = some (roundV (some [fx, fy])) := by subst hL; simp only [bc]; rfl
    clear hL hs10 c1 c2 c3 c7 c9 c10 c11 hv9 hc9 hp9 hn10
    leave
    resume k10
    calleeL raw_fromRaw q C (d + 1) _ s10 w6 m2 q2 (Host.slice sample 0 1088) 1024 16
    rintro _ _ m _ h11 q11 ⟨rfl, hs, hw⟩ _
    same hs hw
    go
    vars L11 hL
    have d1' : L11 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc, d1]
    have d2' : L11 n!"name" = some (nat name) := by subst hL; simp only [bc, d2]
    have d3' : L11 n!"frames" = some (roundV (some [fx, fy])) := by subst hL; simp only [bc, d3]
    have d4' : L11 n!"material" = some (materialV m) := by subst hL; simp only [bc]
    clear hL d1 d2 d3
    by_cases hn : name < 12
    rotate_left
    · go
      rw [← u2]
      refine Ends.returns m2 q2 (.pure _) ⟨⟨p2, fun _ g => ?_⟩, .inr ⟨_, _, rfl, rfl, d3', d4', d1', d2'⟩⟩
      exact absurd (hw2.symm.trans (show s10.world.store r = s3.world.store r from g)) (ne _ rfl)
    have dr : roundV (some [fx, fy]) = .obj (.inst .RoundFrames [bytesV [], .tup [bytesV fx, bytesV fy]]) := rfl
    go
    clear dr
    op e11
    rcases hk : insertKey x6.dev.recovery name (fx, fy) with _ | t
    · go
      raises (.bind_raised (.fails (by val [fs2, hw2, insertRow_eq, hk]))), (by posts f2)
    go
    returns (.bind (.done (by val [fs2, hw2, insertRow_eq, hk])) (.pure _)), ⟨⟨by dsimp only; posts f2.putStore, fun _ g => ?_⟩,
      .inr ⟨_, _, rfl, rfl, d3', d4', d1', d2'⟩⟩
    refine absurd ?_ (ne {x6 with dev := {x6.dev with recovery := t}} rfl)
    exact Eq.trans (by go) g
  clear m2 q2 f2 fs2 eo2 ec2
  rintro x fl L s3 w3 h3 q3 ⟨p3, _, _, hx, _, _⟩
  have p4 : PostM 1 r a n s w s3 w3 := PostM.next p2 e2 p3 (by omega)
  rcases hx with ⟨rfl, rfl⟩ | ⟨frames, m, rfl, rfl, g1, g2, g3, g4⟩
  · ev []
    exact Ends.returns h3 q3 (.pure _) ⟨rfl, p4⟩
  obtain ⟨n3, e3, _, _⟩ := p4.ep
  have f3 := p4.files
  parts e3
  obtain ⟨kvs3, ep3, hp3⟩ := e3.pend
  obtain ⟨kvs', hk, hp'⟩ := hp3.put name m
  simp only [bc] at hk
  go
  returns (.pure _), ⟨rfl, PostM.next (c2 := 0) p4 e3 ?_ (by omega)⟩
  marks e3, n3, (f3.withHandle _), hp'

end BCRun
