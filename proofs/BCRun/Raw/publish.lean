import BCRun.Raw.commit
import BCRun.Raw.stage
import BCRun.Raw.floor
import BCRun.Raw.marksOf

set_option autoImplicit false

/-! `controller.Controller._publish`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def publish_sc : Scope :=
  ⟨[n!"self", n!"serial", n!"names", n!"marks", n!"row", n!"pending"], [], [], Controller_publish_around.imports⟩

/-- `row[3:6] != (depth, serial, 0)`: epoch, serial and the mark of a revoked pair. -/
@[bc] theorem row_triple (x0 x1 x2 x6 x7 x8 : V) (e n a b : Nat) (r : Bool) :
    eqVs (cut [x0, x1, x2, .lit (.int e), .lit (.int n), bit r, x6, x7, x8] 3 6)
      [.lit (.int a), .lit (.int b), .lit (.int 0)] = some (decide (e = a ∧ n = b ∧ r = false)) := by
  have c : cut [x0, x1, x2, .lit (.int e), .lit (.int n), bit r, x6, x7, x8] 3 6 =
    [.lit (.int e), .lit (.int n), bit r] := rfl
  rw [c]
  by_cases h1 : e = a <;> by_cases h2 : n = b <;> cases r <;> simp [eqVs, eqV, bit, nat, constEq, h1, h2]

theorem floor_runs {q : Prop} {w : World} {u : Supply} {z : Host.Policy} (h : w.policy = some z) :
    Runs q Host.Controller.floor w u (.ok (z.sender, z.receiver)) w u :=
by
  have e : Runs q (Host.Policy.read) w u (.ok z) w u := by unfold Host.Policy.read; exact .done (by simp [h])
  have m : Runs q Host.mayRefuse w u (.ok ()) w u := by unfold Host.mayRefuse Host.look; exact .done rfl
  exact .bind m (.bind (.bind e (.pure _)) (.bind m (.pure _)))

/-- `now < old` for one pair of the generator. -/
def older (v : V) : Bool := match v with | .tup [.lit (.int a), .lit (.int b)] => decide (a < b) | _ => false

def publish_gen (C : Crypto) (k a b x y : Nat) (s : St) :
    GenOf C .Controller_publish 0 [] k s [.tup [nat a, nat x], .tup [nat b, nat y]] (fun v => boolV (older v)) where
  tgt := .tuple (.cons (.name n!"now") (.cons (.name n!"old") .nil))
  itr := .call (.name n!"zip") (.cons (.name n!"marks") (.cons (.call (.attr (.name n!"self") n!"_floor") .nil [] .nil) .nil)) [] .nil
  elt := Controller_publish_0_elt
  cx := Controller_publish_0_around
  c := Controller_publish_0_code
  same := Controller_publish_0_same
  code := rfl
  sc := ⟨[dot0, n!"now", n!"old"], [], [n!"self", n!"serial", n!"names", n!"marks", n!"row", n!"pending"],
    Controller_publish_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run _ v hv L t ha ht hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine ⟨PyBC.Env.set (PyBC.Env.set L n!"now" (some (nat a))) n!"old" (some (nat x)), (ha.put (by decide) _).put (by decide) _, by simp only [bc], ?_⟩
      simp only [bc, Controller_publish_0_elt, ht, older]
    · refine ⟨PyBC.Env.set (PyBC.Env.set L n!"now" (some (nat b))) n!"old" (some (nat y)), (ha.put (by decide) _).put (by decide) _, by simp only [bc], ?_⟩
      simp only [bc, Controller_publish_0_elt, ht, older]

/-- The checkpoint moves to the marks of the two endpoints, first in the policy with a new stamp, then in the
registry. -/
theorem raw_publish (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (c : CAdr) (na nb : Nat) (hc : Ct s w c na nb) (ht : s.txns.lookup c.pol = none) (serial : Nat) (names : List Nat)
    (hs : q → Sound w)
    (hb : q → RowFits w.ctl.depth serial (w.handle w.ctl.a).mark (w.handle w.ctl.b).mark ∧
      ∀ n ∈ names, n < 9223372036854775808) :
    Ends q s.txns (Host.Controller.publish serial names) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostP c s w s' w') (fun s' w' => PostP c s w s' w')
      (call C (d + 4) .Controller_publish none y [.obj (.ref c.obj), nat serial, .tup (names.map nat)] [] s) := by
  refine of_tree Controller_publish_same C (d + 3) .Controller_publish none rfl y _ _ s publish_sc
    [n!"self", n!"serial", n!"names"] false 0 rfl rfl rfl rfl rfl rfl ?_
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  ev [Controller_publish_src, Src.eval, Controller_publish_body, Controller_publish_0_gens, h, h1]
  simp only [Host.Controller.publish, tr]
  go
  mcall raw_marksOf q C (d + 2) noYield s w h hq w.ctl.a w.ctl.b c.a c.b c.ca c.cb na nb hc.ca hc.cb hc.ea hc.eb => fun e => e.elim
  rintro _ s1 _ w1 m1 q1 ⟨rfl, rfl, e2, e3⟩
  obtain rfl := e2.symm
  obtain rfl := e3.symm
  go
  clear m1 q1
  piece policy_with (c := c) (Q := fun s s2 w2 => PostP c s w s2 w2)
    (R := fun x fl L2 _ => fl = .go ∧ x ≠ 0 ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧ L2 n!"serial" = some (nat serial) ∧
      L2 n!"names" = some (.tup (names.map nat)) ∧ L2 n!"pending" = some (namedV x) ∧
      L2 n!"marks" = some (.tup [nat (w.handle w.ctl.a).mark, nat (w.handle w.ctl.b).mark]))
    (PostP.keeps c w) h hq f hp ht (fun _ _ p f => .refl p f) (by ev [h, h1]) ?_
  · intro s1 m1 q1 u1 wo hp1 tx nx cells
    have h2 := hp1.obj
    have h3 := hp1.conn
    have l1 := hp1.obj_lt
    have l2 := hp1.pol_lt
    have l3 := hp1.ne
    have l4 := hp1.ne.symm
    have f1 : Files s1.world w := by rw [wo]; exact f
    have fp := f1.policy
    clear u1 wo tx nx cells hp
    ev [m1, h2, h3]
    dop e1
    rcases hz : s1.world.policy with _ | z
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind_raised (.fails (by simp [fp, hz]))) (by paper f1)
    have wz : w.policy = some z := fp.trans hz
    have fr : ∀ u, Runs q Host.Controller.floor w u (.ok (z.sender, z.receiver)) w u := fun u => floor_runs wz
    refine Done.stepL (.done (by simp only [wz, Option.map_some]; rfl)) ?_
    go
    by_cases k1 : z.pair = w.ctl.pair
    rotate_left
    · refine Done.stepL (fr _) ?_
      go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (by paper f1)
    by_cases k2 : z.epoch = w.ctl.depth ∧ z.serial = serial ∧ z.revoked = false
    rotate_left
    · refine Done.stepL (fr _) ?_
      go
      have k3 : ¬ z.epoch = w.ctl.depth ∨ ¬ z.serial = serial ∨ z.revoked = true ∨
          (w.handle w.ctl.a).mark < z.sender ∨ (w.handle w.ctl.b).mark < z.receiver := by
        rcases Decidable.not_and_iff_not_or_not.mp k2 with k | k
        · exact .inl k
        rcases Decidable.not_and_iff_not_or_not.mp k with k | k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl (by simpa using k)))
      rw [ite_eq_left k3]
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) .raise (by paper f1)
    have k3 := k2
    obtain ⟨k4, k5, k6⟩ := k3
    go
    clear fr
    have p1 : PostP c s1 w (s1.setEnv e1) w := by paper f1
    have hp2 := hp1.env e1
    lcall raw_floor q C (d + 1) noYield (s1.setEnv e1) w m1 (by calm) f1 c.obj c.pol _ _ hp2.desk
      (fun x y k => ((hs x).1 y k).1) => fun e => p1.trans (Mem.postP e hp2 f1)
    rintro _ s2 _ w2 m2 q2 ⟨rfl, ⟨z', hz', rfl⟩, hm⟩
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans wz)
    have p2 := p1.trans (Mem.postP hm hp2 f1)
    rw [hm.world] at p2 ⊢
    clear hm hz' p1 hp2
    obtain ⟨n2, hp3⟩ := p2.pc
    have h4 := hp3.obj
    have h5 := hp3.conn
    have l5 := hp3.obj_lt
    have l6 := hp3.pol_lt
    have f2 := p2.files
    have hz2 : s2.world.policy = some z' := f2.policy.symm.trans wz
    go
    search publish_gen C _ _ _ _ _ _, older
    simp only [List.any_cons, List.any_nil, older]
    go
    refine Done.ite (fun _ => ?_) (fun hge => ?_)
    · go
      exact Ends.exc (by left) m2 (by calm) (isExc _ _) .raise (p2.trans (by paper f2))
    go
    have t2 := p2.grow.txns
    clear k1 k2 k4 k5 k6
    dop e2 with exact p2.trans (by paper f2)
    by_cases hf : (w.handle w.ctl.a).mark < 9223372036854775808 ∧ (w.handle w.ctl.b).mark < 9223372036854775808
    rotate_left
    · -- a mark does not fit into the column
      have nq : ¬ q := fun x => hf ⟨(hb x).1.2.2.1, (hb x).1.2.2.2⟩
      by_cases j1 : (w.handle w.ctl.a).mark < 9223372036854775808
      · have j2 : ¬ (w.handle w.ctl.b).mark < 9223372036854775808 := fun x => hf ⟨j1, x⟩
        clear nq
        go
        exact Ends.exc (by left) m2 (by calm) (isExc _ _) (.bind_raised (.refused fun x =>
          j2 (hb x).1.2.2.2)) (p2.trans (by paper f2))
      · clear nq
        go
        exact Ends.exc (by left) m2 (by calm) (isExc _ _) (.bind_raised (.refused fun x =>
          j1 (hb x).1.2.2.1)) (p2.trans (by paper f2))
    obtain ⟨j1, j2⟩ := hf
    go
    refine Done.stepL (.done (by simp only [wz, Option.map_some]; rfl)) ?_
    at_call s3 e3 w3 e4
    have p3 : PostP c s1 w s3 w3 := by
      rw [← e3, ← e4]
      clear e3 e4
      exact p2.trans (by paper f2.setPolicy _ with fun x => ⟨fun z e => by
        cases e
        exact ⟨⟨Nat.le_trans (x.1 _ wz).1.1 (Nat.not_lt.mp fun k => hge (.inl k)),
          Nat.le_trans (x.1 _ wz).1.2 (Nat.not_lt.mp fun k => hge (.inr k))⟩, (x.1 _ wz).2⟩, x.2⟩)
    have m3 : s3.mode = .live := by rw [← e3]; exact m2
    have q3 : q → Quiet s3.env := by rw [← e3]; calm
    have u3 : supply s2.env = supply s3.env := by rw [← e3]; clear e3 e4; left
    have t3 := p3.grow.txns
    clear e3 e4
    obtain ⟨n3, hp4⟩ := p3.pc
    lcall raw_stage q C d noYield s3 w3 m3 q3 p3.files c n3 hp4 (fun x y k => ((p3.sound (hs x)).1 y k).2) => p3.trans
    rintro _ s4 x w4 m4 q4 ⟨rfl, hx, p4⟩
    go
    exact Ends.ret rfl m4 q4 (.pure _) ⟨p3.trans p4, rfl, hx, by go, by go, by go, by go, by go⟩
  · rintro x fl L1 s1 w1 m1 q1 ⟨p1, rfl, hx, g1, g2, g3, g4, g5⟩
    obtain ⟨n1, hp1⟩ := p1.pc
    have h2 := hp1.obj
    have ho : w1.handle = w.handle := by rw [p1.only]
    have ed : w1.ctl.depth = w.ctl.depth := by rw [p1.same]
    have t1 := p1.grow.txns
    have hl1 : ∀ t ∈ s1.txns, t.1 < s1.next := by
      rw [t1]; exact fun t k => Nat.lt_of_lt_of_le (hl t k) p1.grow.next
    simp only [nat, namedV] at g2 g4 g5
    go
    have com := raw_commit q C d noYield s1 w1 m1 q1 p1.files hl1 c n1 hp1 w.ctl.depth serial
      (w.handle w.ctl.a).mark (w.handle w.ctl.b).mark x hx names hb
      (fun k => (p1.sound (hs k)).2)
    simp only [nat, namedV] at com
    mcall com => p1.trans
    rintro _ s2 _ w2 m2 q2 ⟨rfl, p2⟩
    go
    exact .ret rfl m2 q2 (.pure _) ⟨rfl, p1.trans p2⟩

end BCRun
