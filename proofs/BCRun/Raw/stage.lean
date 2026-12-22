import BCRun.Raw.history

set_option autoImplicit false

/-! `Controller._stage`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def stage_sc : Scope := ⟨[n!"self", n!"pending"], [], [], Controller_stage_around.imports⟩

/-- A new stamp is drawn and written to the policy, inside the open transaction of the caller. -/
theorem raw_stage (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (c : CAdr) (n : Nat)
    (hc : Pc s w c n)
    (hm : q → ∀ x, w.policy = some x → x.prior ≠ 0 ∧ x.pending ≠ 0) :
    Ends q s.txns Host.Controller.stage w (supply s.env)
      (fun x v s' w' => v = namedV x ∧ x ≠ 0 ∧ PostP c s w s' w')
      (fun s' w' => PostP c s w s' w')
      (call C (d + 3) .Controller_stage none y [.obj (.ref c.obj)] [] s) := by
  refine of_tree Controller_stage_same C (d + 2) .Controller_stage none rfl y _ _ s stage_sc
    [n!"self"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have h1 := hc.obj
  have h2 := hc.conn
  have l1 := hc.obj_lt
  have l2 := hc.pol_lt
  have l3 := hc.ne
  have fp := f.policy
  ev [Controller_stage_src, Src.eval, Controller_stage_body, h, h1, h2]
  simp only [Host.Controller.stage, tr]
  splits
  · exact .exc (by left) h hq (isExc _ _) .raise (by closing)
  mcall raw_history q C d noYield s w h hq f c.obj c.pol n _ hc.desk rfl hm => fun e => Mem.postP e hc f
  rintro _ s1 _ w1 m1 q1 ⟨rfl, ⟨z, hz, hx, k1, k2⟩, hw⟩
  replace hx := hx.symm
  have pp := hw.postP hc f
  obtain ⟨n1, hc1⟩ := pp.pc
  have h3 := hc1.obj
  have h4 := hc1.conn
  have l4 := hc1.obj_lt
  have l5 := hc1.pol_lt
  have t1 := pp.grow.txns
  obtain ⟨rfl, -, g⟩ := hw
  ev [m1, h3]
  splits
  · exact .exc (by left) m1 q1 (isExc _ _) .raise pp
  rename_i hin
  have hst : w1.ctl.stamp ≠ 0 := by
    intro e
    rw [e, ← hx] at hin
    simp [Ne.symm k1, Ne.symm k2] at hin
  clear k1 k2
  have f1 := pp.files
  have hz1 : s1.world.policy = some z := by rw [← f1.policy]; exact hz
  rcases ht : s1.env.tokens with _ | ⟨t, ts⟩
  · go
    exact .exc (by left) m1 q1 (isExc _ _) (.bind_raised (.no_token_of ht)) pp
  · go
    refine .step (.token_of ht) ?_
    dop e1 with exact pp.trans (by paper f1)
    exact .ret (by left) m1 (by calm) (.bind (.done (by rw [hz]; rfl)) (.pure _))
      ⟨rfl, Nat.succ_ne_zero _, pp.trans (by paper f1.setPolicy _ with fun x => ⟨fun z' e => by cases e; exact ⟨(x.1 z hz).1, hst, Nat.succ_ne_zero _⟩, x.2⟩)⟩

end BCRun
