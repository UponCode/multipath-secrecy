import BCRun.Raw.witness

set_option autoImplicit false

/-! `controller.Controller._commit`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref SiteRow)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def commit_sc : Scope :=
  ⟨[n!"self", n!"epoch", n!"serial", n!"marks", n!"pending", n!"names"], [], [], Controller_commit_around.imports⟩

set_option hygiene false in
/-- `self._stamp = pending` after the registry has answered. -/
local macro "set_stamp_and_return" : tactic => `(tactic| (
  rintro _ s1 _ w1 m1 q1 ⟨_, p1⟩
  have pp := p1.postP hc
  obtain ⟨n1, hc1⟩ := pp.pc
  have h3 := hc1.obj
  have h4 := hc1.conn
  have l4 := hc1.obj_lt
  have l5 := hc1.pol_lt
  have l6 := hc1.ne
  have l7 := hc1.ne.symm
  go
  exact .ret (by left) m1 q1 (.pure _) ⟨rfl, pp.trans (by paper pp.files.setCtl _)⟩))

/-- The registry gets the new checkpoint and the names; then the stamp of the object is the new one. The conditions
under `q`: all numbers fit into the columns, and the end of the registered range is a label of eight bytes. -/
theorem raw_commit (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (c : CAdr) (n : Nat) (hc : Pc s w c n) (epoch serial m1 m2 pending : Nat) (hp : pending ≠ 0) (names : List Nat)
    (hb : q → RowFits epoch serial m1 m2 ∧ ∀ n ∈ names, n < 9223372036854775808)
    (hh : q → SiteOk w) :
    Ends q s.txns (Host.Controller.commit epoch serial (m1, m2) pending names) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostP c s w s' w') (fun s' w' => PostP c s w s' w')
      (call C (d + 3) .Controller_commit none y [.obj (.ref c.obj), nat epoch, nat serial, .tup [nat m1, nat m2],
        namedV pending, .tup (names.map nat)] [] s) := by
  refine of_tree Controller_commit_same C (d + 2) .Controller_commit none rfl y _ _ s commit_sc
    [n!"self", n!"epoch", n!"serial", n!"marks", n!"pending", n!"names"] false 0 rfl rfl rfl rfl rfl rfl ?_
  have h1 := hc.obj
  ev [Controller_commit_src, Src.eval, Controller_commit_body, h, h1]
  simp only [Host.Controller.commit, tr]
  have wit := fun lab => raw_witness q C d noYield s w h hq f hl w.ctl.pair epoch serial m1 m2 w.ctl.owner pending true
    false false [w.ctl.stamp] [namedV w.ctl.stamp] (fun x => memV_names false x [w.ctl.stamp]) names lab
    (fun x _ => hb x) hh
  simp only [ownerV_ne hc.owner, ownerV_ne hp, nat, siteV, namedV, boolV] at wit
  by_cases hn : names.isEmpty = false
  · have wit := wit (some w.ctl.label)
    simp only [optLabel, labelV_eq] at wit
    go
    mcall wit => fun e => PostS.postP e hc
    set_stamp_and_return
  · have wit := wit none
    simp only [optLabel, noneV] at wit
    go
    mcall wit => fun e => PostS.postP e hc
    set_stamp_and_return

end BCRun
