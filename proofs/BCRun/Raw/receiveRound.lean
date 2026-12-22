import BCRun.Mark
import BCRun.Comp
import BCRun.Cells
import BCRun.Loose3
import BCRun.Loop
import BCRun.Lists
import BCRun.Raw.live
import BCRun.Raw.children
import BCRun.Raw.confirm
import BCRun.Raw.streamReceive

set_option autoImplicit false

/-! `Endpoint.receive_round`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def receiveRound_sc : Scope := ⟨[n!"self", n!"frames", n!"size", n!"routes", n!"claimed_tag", n!"_", n!"payload",
  n!"last", n!"pad", n!"raw", n!"material"], [n!"name"], [], Endpoint_receiveRound_around.imports⟩

theorem receiveRound_cells : receiveRound_sc.cell = [n!"name"] := rfl

/-- `route_name != name` for a parsed frame. -/
def otherName (name : Nat) (v : V) : Bool :=
  match v with
  | .tup [.lit (.int n), _] => decide (n ≠ name)
  | _ => false

/-- The generator `(route_name != name for route_name, _ in routes)`. -/
def receiveRound_gen (C : Crypto) (k c : Nat) (name : Nat) (s : St) (hc : c ≠ k)
    (h : s.cell c = some (.var (some (nat name)))) (ps : List (Nat × Bytes)) :
    GenOf C .Endpoint_receiveRound 0 [.obj (.ref c)] k s (ps.map framePair) (fun v => boolV (otherName name v)) where
  tgt := (.tuple (.cons (.name n!"route_name") (.cons (.name n!"_") .nil)))
  itr := (.name n!"routes")
  elt := Endpoint_receiveRound_0_elt
  cx := Endpoint_receiveRound_0_around
  c := Endpoint_receiveRound_0_code
  same := Endpoint_receiveRound_0_same
  code := rfl
  sc := ⟨[dot0, n!"route_name", n!"_"], [], [n!"self", n!"frames", n!"size", n!"routes", n!"claimed_tag", n!"payload",
    n!"last", n!"pad", n!"raw", n!"material", n!"name"], Endpoint_receiveRound_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"name"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"name" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (nat name))) := by rw [hj c hc, h]
    refine ⟨PyBC.Env.set (PyBC.Env.set L n!"route_name" (some (nat p.1))) n!"_" (some (bytesV p.2)),
      ?_, by simp only [bc], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide)), env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_receiveRound_0_elt, ht, hL, hx, otherName]
    simp only [decide_not]

theorem parseFrame_tail {q : Prop} {b : Bytes} {w w' : World} {u u' : Supply} {x : Nat × Bytes}
    (h : Runs q (Host.parseFrame b 1104) w u (.ok x) w' u') : x.1 < 4294967296 ∧ (List.drop 1088 x.2).length = 16 := by
  refine ⟨parseFrame_small h, ?_⟩
  obtain ⟨p, c, h, _⟩ := h
  have h := h [] []
  unfold Host.parseFrame at h
  split at h
  · exact nomatch h
  · dsimp only at h
    split at h
    · exact nomatch h
    · injection h with h; injection h with h; subst h
      simp only [decide_eq_true_eq, ne_eq, Decidable.not_not] at *
      simp only [List.length_drop]
      omega

set_option maxHeartbeats 1000000 in
/-- `self.receive_round(frames)`: Bob parses the two frames, and the step gives them to `_stream_receive`. -/
theorem raw_receiveRound (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) (frames : List Bytes) :
    Ends q s.txns (Host.Endpoint.receiveRound C r frames) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 4) .Endpoint_receiveRound none y [.obj (.ref a.obj), .obj (.inst .RoundFrames [bytesV [], routesV frames])] [] s) := by
  refine of_tree_shared Endpoint_receiveRound_same C (d+3) .Endpoint_receiveRound none rfl y _ _ s receiveRound_sc
    [n!"self", n!"frames"] false 3 rfl rfl (by rfl) rfl rfl ?_
  parts e
  ev [routesV, Endpoint_receiveRound_src, Src.eval, Endpoint_receiveRound_body, h, e.obj, receiveRound_cells]
  simp only [Host.Endpoint.receiveRound, tr]
  by_cases hr : (w.handle r).role = .bob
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
  have new : ∀ i, s.next ≤ i → i ∉ a.own := by intro i hi; simp [Adr.own]; omega
  proceed k0
  callee raw_liveSame q C (d + 1) _ s0 w r a n2 m2 q2 f2 e2 hl
  rintro _ _ _ _ h1 q1 ⟨rfl, hs, hw⟩
  same hs hw
  go
  by_cases h2 : frames.length = 2
  rotate_left
  · go
    raises .raise, (by posts f2)
  obtain ⟨f0, f1, rfl⟩ : ∃ f0 f1, frames = [f0, f1] := by
    rcases frames with _ | ⟨f0, _ | ⟨f1, _ | ⟨_, _⟩⟩⟩ <;> simp at h2
    exact ⟨_, _, rfl⟩
  go
  refine Done.step (.done rfl) ?_
  simp only [Host.mapEach, tr]
  here s1 hs1
  have k1 : Rest q (supply s.env) 0 r a n s w s1 w := by
    subst hs1; exact ⟨m2, q2, u2, by posts f2⟩
  have hv1 : s1.cell s.next = some (.var none) := by subst hs1; go
  have hi1 : s1.cell s0.next = some (.iter [bytesV f1]) := by subst hs1; go
  have hc1 : s1.cell (s0.next + 1) = some (.list []) := by subst hs1; go
  have hn1 : s0.next + 1 < s1.next := by subst hs1; go; omega
  clear hs1 hv
  depart
  proceed k1
  calleeRun raw_parseFrame q C (d + 2) _ s1 w m2 q2 f0 1104
  rintro _ _ ⟨x0, b0⟩ _ h3 q3 ⟨rfl, hs, hw⟩ r0
  same hs hw
  obtain ⟨z0, t0⟩ : x0 < 4294967296 ∧ (List.drop 1088 b0).length = 16 := parseFrame_tail r0
  clear r0
  go
  here s2 hs2
  have k2 : Rest q (supply s.env) 0 r a n s w s2 w := by
    subst hs2
    exact ⟨m2, q2, u2, (p2.setCell _ _ (by omega) (new _ (by omega))).setCell _ _ (by omega) (new _ (by omega))⟩
  have hv2 : s2.cell s.next = some (.var none) := by subst hs2; go
  have hi2 : s2.cell s0.next = some (.iter []) := by subst hs2; go
  have hc2 : s2.cell (s0.next + 1) = some (.list [framePair (x0, b0)]) := by subst hs2; go
  have hn2 : s0.next + 1 < s2.next := by subst hs2; go
  clear hs2 hv1 hi1 hc1 hn1
  depart
  proceed k2
  calleeRun raw_parseFrame q C (d + 2) _ s2 w m2 q2 f1 1104
  rintro _ _ ⟨x1, b1⟩ _ h4 q4 ⟨rfl, hs, hw⟩ r1
  same hs hw
  have t1 : (List.drop 1088 b1).length = 16 := (parseFrame_tail r1).2
  have t2 : (List.replicate 16 (0 : UInt8)).length = 16 := rfl
  clear r1
  have t3 : (Host.xorBytes (List.replicate 16 (0 : UInt8)) (List.drop 1088 b0)).length = 16 := by
    simp [Host.xorBytes, t0]
  simp only [Host.each, Host.xorB, t0, t1, t2, t3, tr]
  go
  here s3 hs3
  vars L3 hL
  have k3 : Rest q (supply s.env) 0 r a n s w s3 w := by
    subst hs3
    refine ⟨m2, q2, u2, ?_⟩
    repeat' first
      | exact p2
      | refine PostM.alloc ?_ _
      | refine PostM.setCell ?_ _ _ (by first | omega | (simp only [bc]; omega)) (new _ (by first | omega | (simp only [bc]; omega)))
  have hv3 : s3.cell s.next = some (.var (some (nat x0))) := by subst hs3; go
  have hc3 : s3.cell (s2.next + 1 + 1) = some (.list [framePair (x0, Host.slice b0 0 1088), framePair (x1, Host.slice b1 0 1088)]) := by
    subst hs3; go
  have hn3 : s2.next + 1 + 1 < s3.next := by subst hs3; go; omega
  have a1 : L3 n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc]
  have a2 : L3 n!"name" = some (.obj (.ref s.next)) := by subst hL; simp only [bc]
  have a3 : L3 n!"routes" = some (.obj (.ref (s2.next + 1 + 1))) := by subst hL; simp only [bc]
  have a4 : L3 n!"claimed_tag" = some (bytesV (Host.xorBytes (Host.xorBytes (List.replicate 16 0) (List.drop 1088 b0)) (List.drop 1088 b1))) := by
    subst hL; simp only [bc]
  clear hs3 hL hv2 hi2 hc2
  simp only [List.getD_cons_zero, List.map_cons, List.map_nil]
  generalize Host.xorBytes (Host.xorBytes (List.replicate 16 0) (List.drop 1088 b0)) (List.drop 1088 b1) = tag at *
  generalize Host.slice b0 0 1088 = c0 at *
  generalize Host.slice b1 0 1088 = c1 at *
  have hs2 : s.next < s2.next := by omega
  depart
  clear t0 t1 t3
  proceed k3
  callee raw_children q C (d + 2) _ s3 w m2 q2 x0
  rintro _ _ _ _ h1 q1 ⟨⟨rfl, rfl, hn1, hn2⟩, hs, hw⟩
  same hs hw
  go
  ev [Endpoint_receiveRound_0_gens]
  go
  obtain ⟨m, hm3⟩ := any_list (C := C) (receiveRound_gen C s3.next s.next x0 (s3.alloc (.iterList (s2.next + 1 + 1) 0)) (by omega)
    (by go) [(x0, c0), (x1, c1)]) (d + 2) (otherName x0) m2 (j := s2.next + 1 + 1) (by omega) (by go) (by go) fun _ _ _ _ => rfl
  rw [hm3]
  clear hm3
  have o1 : [framePair (x0, c0), framePair (x1, c1)].any (otherName x0) = decide (x1 ≠ x0) := by
    simp [framePair, otherName, nat]
  have o2 : [(x0, c0), (x1, c1)].any (fun x => decide (x.1 ≠ x0)) = decide (x1 ≠ x0) := by simp
  simp only [List.map_cons, List.map_nil, o1, o2, tr]
  clear o1 o2
  by_cases hx : x1 = x0
  rotate_left
  · go
    raises .raise, (by posts f2)
  subst hx
  go
  here s4 hs4
  have k4 : Rest q (supply s.env) 0 r a n s w s4 w := by
    subst hs4; exact ⟨m2, q2, u2, (p2.alloc _).setCell _ _ (by omega) (new _ (by omega))⟩
  have hc4 : s4.cell (s2.next + 1 + 1) = some (.list [framePair (x1, c0), framePair (x1, c1)]) := by
    have := Nat.ne_of_lt hn3
    subst hs4; go
  have hv4 : s4.cell s.next = some (.var (some (nat x1))) := by
    have : s.next ≠ s3.next := by omega
    subst hs4; go
  have hn4 : s2.next + 1 + 1 < s4.next := by subst hs4; go; omega
  clear hs4 hv3 hc3 hn3
  depart
  proceed k4
  rw [← u2]
  have hm1 : q → (w.handle r).mark + 1 < 9223372036854775808 := hm
  piece step_with (K := fun x fl _ _ _ => fl = .ret (optB x)) m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht) hm1 (by go) ?_
  · intro x s5 z st
    obtain ⟨h5, q5, f5, e5, hx⟩ := st.body f2 z
    have hc5 : s5.cell (s2.next + 1 + 1) = some (.list [framePair (x1, c0), framePair (x1, c1)]) := by
      rw [st.cells _ hn4]; exact hc4
    have hv5 : s5.cell s.next = some (.var (some (nat x1))) := by
      rw [st.cells _ (by omega)]; exact hv4
    have hn5 : s2.next + 1 + 1 < s5.next := Nat.lt_of_lt_of_le hn4 st.next
    clear st m2 q2 u2 f2 e2 p2 ln2 k4 hv4 hc4 hn4
    have fs5 := f5.store
    parts e5
    go
    op e6
    tr1 [fs5, hx]
    by_cases hp : x.dev.phase = 0
    rotate_left
    · go
      raises .raise, (by posts f5)
    go
    here s6 hs6
    have k6 : Rest q (supply s5.env) 0 r a n2 s5 w s6 w := by
      subst hs6; exact ⟨h5, by assumption, by left, by posts f5⟩
    have hc6 : s6.cell (s2.next + 1 + 1) = some (.list [framePair (x1, c0), framePair (x1, c1)]) := by
      have := Nat.ne_of_lt hn5
      subst hs6; go
    have hv6 : s6.cell s.next = some (.var (some (nat x1))) := by
      have : s.next ≠ s5.next := by omega
      subst hs6; go
    have hn6 : s2.next + 1 + 1 < s6.next := by subst hs6; go; omega
    have hw6 : s6.world = s5.world := by subst hs6; go
    clear hs6 hv5 hc5 hn5 hp
    proceed k6
    rw [← hw6] at hx
    calleeL raw_streamReceive q C d _ s6 w r a _ m2 q2 f2 e2 x1 (x1, c0) (x1, c1) tag (s2.next + 1 + 1) hn6
      (new _ (by omega)) hc6 (by omega)
    rintro _ s7 v w7 h7 q7 ⟨rfl, p7, up⟩ _
    ev []
    refine Ends.returns h7 q7 (.pure _) ⟨⟨PostM.next p2 e2 p7 (by omega), fun _ g => ?_⟩, rfl⟩
    exact absurd (up x x hx ((g.trans (congrArg (fun w : World => w.store r) hw6.symm)).trans hx)) (Nat.lt_irrefl _)
  · rintro x _ L s3 w3 h3 q3 ⟨p3, _, _, rfl, _, _⟩
    ev []
    exact Ends.returns h3 q3 (.pure _) ⟨rfl, PostM.next p2 e2 p3 (by omega)⟩

end BCRun
