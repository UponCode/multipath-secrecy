import BCRun.Raw.witness

set_option autoImplicit false

/-! `controller.Controller.revoke`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def revoke_sc : Scope :=
  ⟨[n!"self", n!"local_error", n!"site_error", n!"updated", n!"exc", n!"status"], [], [], Controller_revoke_around.imports⟩

/-- The controller is disabled in memory, then in the policy, then in the registry; if one of the two files was
not changed, it raises after both attempts. -/
theorem raw_revoke (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (c : CAdr) (n : Nat) (hc : Pc s w c n) (ht : s.txns.lookup c.pol = none) (hs : q → Sound w) :
    Ends q s.txns Host.Controller.revoke w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostP c s w s' w') (fun s' w' => PostP c s w s' w')
      (call C (d + 3) .Controller_revoke none y [.obj (.ref c.obj)] [] s) := by
  refine of_tree Controller_revoke_same C (d + 2) .Controller_revoke none rfl y _ _ s revoke_sc
    [n!"self"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have h1 := hc.obj
  have h3 := hc.conn
  have l1 := hc.obj_lt
  have l2 := hc.pol_lt
  have l3 := hc.ne
  have l4 := hc.ne.symm
  ev [Controller_revoke_src, Src.eval, Controller_revoke_body, h, h1]
  simp only [Host.Controller.revoke, tr]
  go
  at_call s0 e0 w0 e1
  have p0 : PostP c s w s0 w0 := by
    rw [← e0, ← e1]
    clear e0 e1
    paper f.setCtl _
  have m0 : s0.mode = .live := by rw [← e0]; exact h
  have q0 : q → Quiet s0.env := by rw [← e0]; exact hq
  have u0 : supply s.env = supply s0.env := by rw [← e0]; rfl
  have t0 : s.txns = s0.txns := p0.grow.txns.symm
  clear e0 e1
  obtain ⟨n0, hc0⟩ := p0.pc
  have h2 := hc0.obj
  have ht0 : s0.txns.lookup c.pol = none := by rw [← t0]; exact ht
  rw [u0, t0]
  piece try_attempt
    (K := fun _ fl L2 s2 w2 => PostP c s0 w0 s2 w2 ∧ fl = .go ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧
      L2 n!"site_error" = some noneV ∧ L2 n!"local_error" = some noneV)
    (E := fun L2 s2 w2 => PostP c s0 w0 s2 w2 ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧ L2 n!"site_error" = some noneV)
    (K' := fun b fl L2 s2 w2 => PostP c s w s2 w2 ∧ fl = .go ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧
      L2 n!"site_error" = some noneV ∧
      (if b then L2 n!"local_error" = some noneV else ∃ d args, L2 n!"local_error" = some (.obj (.exc d args))))
    (E' := fun _ s2 w2 => PostP c s w s2 w2) ?_ ?_ ?_ ?_
  · -- the policy
    lpiece policy_withL (Q := fun s s2 w2 => PostP c s w0 s2 w2)
      (R := fun _ fl L2 _ => fl = .go ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧
        L2 n!"site_error" = some noneV ∧ L2 n!"local_error" = some noneV)
      (RE := fun L2 => L2 n!"self" = some (.obj (.ref c.obj)) ∧ L2 n!"site_error" = some noneV)
      (PostP.keeps c w0) ⟨by go, by go⟩ (fun _ _ _ _ x => ⟨x.2.1, x.2.2.1⟩) m0 q0 p0.files hc0 ht0 (fun _ _ p f => .refl p f)
      (by ev [m0, h2]) ?_
    · intro s1 m1 q1 u1 wo hp1 tx nx cells
      have h4 := hp1.obj
      have h5 := hp1.conn
      have l5 := hp1.obj_lt
      have l6 := hp1.pol_lt
      have f1 : Files s1.world w0 := by rw [wo]; exact p0.files
      have fp := f1.policy
      clear u1 wo tx nx cells
      ev [m1, h4, h5]
      dop e1 with exact ⟨by paper f1, by go, by go⟩
      rcases hz : s1.world.policy with _ | z
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind_raised (.fails (by simp [fp, hz])))
          ⟨by paper f1, by go, by go⟩
      have wz : w0.policy = some z := fp.trans hz
      by_cases k : z.pair = w0.ctl.pair
      · go
        exact Ends.ret (by left) m1 (by calm) (.bind (.done (by simp only [wz, k, Option.map_some, ite_true]; rfl)) (.pure _))
          ⟨by paper f1.setPolicy _ with fun x => ⟨fun z' e => by cases e; exact x.1 z wz, x.2⟩, rfl, by go, by go, by go⟩
      · go
        exact Ends.exc (by left) m1 (by calm) (isExc _ _)
          (.bind (.done (by simp only [wz, k, Option.map_some, ite_false]; rfl)) .raise)
          ⟨by paper ⟨f1.store, f1.anchor, f1.staged, f1.stagedAnchor, wz, f1.site⟩, by go, by go⟩
    · rintro _ fl L1 s1 w1 m1 q1 ⟨p1, rfl, g1, g2, g3⟩
      go
      exact Ends.ret rfl m1 q1 (.pure _) ⟨p1, rfl, g1, g2, g3⟩
  · rintro fl L1 s1 w1 m1 q1 ⟨p1, rfl, g1, g2, g3⟩
    go
    exact Ends.ret rfl m1 q1 (.pure _) ⟨p0.trans p1, rfl, g1, g2, by go⟩
  · rintro _ L1 s1 w1 m1 q1 ⟨k, args, rfl, hk⟩ ⟨p1, g1, g2⟩
    go
    exact Ends.returns m1 q1 (.pure _) ⟨p0.trans p1, rfl, by go, by go, k, args, by go⟩
  · intro v L1 s1 m1
    go
    exact ⟨_, _, rfl⟩
  · rintro b fl L1 s1 w1 m1 q1 ⟨p1, rfl, g1, g2, g3⟩
    obtain ⟨n1, hp1⟩ := p1.pc
    have h4 := hp1.obj
    have t1 : s1.txns = s0.txns := p1.grow.txns.trans t0
    have hl1 : ∀ t ∈ s1.txns, t.1 < s1.next := by
      rw [t1, ← t0]; exact fun t k => Nat.lt_of_lt_of_le (hl t k) p1.grow.next
    go
    piece try_attempt
      (K := fun _ fl L2 s2 w2 => PostP c s w s2 w2 ∧ fl = .go ∧ L2 = L1)
      (E := fun L2 s2 w2 => PostP c s w s2 w2 ∧ L2 = L1)
      (K' := fun b fl L2 s2 w2 => PostP c s w s2 w2 ∧ fl = .go ∧ L2 n!"self" = some (.obj (.ref c.obj)) ∧
        L2 n!"local_error" = L1 n!"local_error" ∧
        (if b then L2 n!"site_error" = some noneV else ∃ d args, L2 n!"site_error" = some (.obj (.exc d args))))
      (E' := fun _ s2 w2 => PostP c s w s2 w2) ?_ ?_ ?_ ?_
    · have wit := raw_witness q C d noYield s1 w1 m1 q1 p1.files hl1 w1.ctl.pair w1.ctl.depth 0 0 0 0 0 false true false [] []
        (fun _ => rfl) [] none (fun _ x => by cases x) (fun k => (p1.sound (hs k)).2)
      simp only [ownerV_zero, List.map_nil, optLabel, nat, siteV, boolV, noneV] at wit
      go
      lcall wit => fun e => ⟨p1.trans (e.postP hp1), rfl⟩
      rintro _ s2 _ w2 m2 q2 ⟨_, p2⟩
      go
      exact Ends.ret rfl m2 q2 (.pure _) ⟨p1.trans (p2.postP hp1), rfl, rfl⟩
    · rintro fl L2 s2 w2 m2 q2 ⟨p2, rfl, rfl⟩
      go
      exact Ends.ret rfl m2 q2 (.pure _) ⟨p2, rfl, g1, rfl, by go⟩
    · rintro _ L2 s2 w2 m2 q2 ⟨k, args, rfl, hk⟩ ⟨p2, rfl⟩
      go
      exact Ends.returns m2 q2 (.pure _) ⟨p2, rfl, by go, by go, k, args, by go⟩
    · intro v L2 s2 m2
      go
      exact ⟨_, _, rfl⟩
    · rintro b2 fl L2 s2 w2 m2 q2 ⟨p2, rfl, j1, j2, j3⟩
      obtain ⟨n2, hp2⟩ := p2.pc
      have h5 := hp2.obj
      cases b
      · obtain ⟨k, args, g3⟩ := g3
        rw [g3] at j2
        cases b2
        · obtain ⟨k2, args2, j3⟩ := j3
          go
          exact Ends.exc rfl m2 q2 (isExc _ _) .raise p2
        · rw [ite_eq_left rfl] at j3
          go
          exact Ends.exc rfl m2 q2 (isExc _ _) .raise p2
      · rw [ite_eq_left rfl] at g3
        rw [g3] at j2
        cases b2
        · obtain ⟨k2, args2, j3⟩ := j3
          go
          exact Ends.exc rfl m2 q2 (isExc _ _) .raise p2
        · rw [ite_eq_left rfl] at j3
          go
          exact Ends.ret rfl m2 q2 (.pure _) ⟨rfl, p2⟩

end BCRun
