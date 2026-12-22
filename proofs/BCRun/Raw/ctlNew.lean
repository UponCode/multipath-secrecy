import BCRun.Raw.ctlOpen

set_option autoImplicit false

/-! `Controller(root, pair, registry=registry)`: the call of the class. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Loose)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The call makes an object in new memory and gives back what `raw_ctlOpen` says about `__init__`. -/
theorem raw_newController (q : Prop) (C : Crypto) (d k : Nat) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (pair : Loose Nat) (hs : q → Sound w)
    (small : q → ∀ x, w.policy = some x → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : ∀ x, w.policy = some x → ∀ w1 : World, w1 = {w with site := w1.site, ctl := w1.ctl} → Boots q C d k x w1) :
    Ends q s.txns (Host.Controller.open pair) w (supply s.env)
      (fun _ v s' w' => ∃ c na nb, v = .obj (.ref c.obj) ∧ Ct s' w' c na nb ∧ c.a.loaded = 0 ∧ c.b.loaded = 0 ∧
        Files s'.world w' ∧ s'.txns = s.txns ∧ Grow [] s s' ∧ (q → Sound w'))
      (fun s' w' => Files s'.world w' ∧ s'.txns = s.txns)
      (callV C (call C (d + 6)) (clsV .Controller) [.obj (.path .root), looseV siteV pair]
        [(n!"registry", .obj (.path .site))] s) := by
  have key := raw_ctlOpen q C d k noYield (s.alloc (.inst .Controller [])) w h hq f
    (fun t m => Nat.lt_succ_of_lt (hl t m)) s.next (cell_new _ _) (Nat.lt_succ_self _) pair hs small boots
  have e : callV C (call C (d + 6)) (clsV .Controller) [.obj (.path .root), looseV siteV pair]
        [(n!"registry", .obj (.path .site))] s =
      match call C (d + 6) .Controller_open none noYield [.obj (.ref s.next), .obj (.path .root), looseV siteV pair, .obj (.path .site)] []
        (s.alloc (.inst .Controller [])) with
      | (.ok _, s1) => (.ok (.obj (.ref s.next)), s1)
      | r => r := rfl
  rw [e]
  clear e
  generalize call C (d + 6) .Controller_open none noYield _ _ _ = r at key
  rcases r with ⟨v | v, s1⟩
  · exact key
  · obtain ⟨m, qu, x, w1, r, -, ⟨c, na, nb, hc, ct, la, lb⟩, f1, g, so⟩ := key
    refine ⟨m, qu, x, w1, r, c, na, nb, by rw [hc], ct, la, lb, f1, g.txns, ?_, so⟩
    exact ⟨Nat.le_trans (Nat.le_succ _) g.next, fun i hi _ => (g.cells i (Nat.lt_succ_of_lt hi) (by simp; omega)).trans
      (by rw [cell_alloc, ite_eq_right (by omega)]), g.txns, g.out, g.saves⟩
end BCRun
