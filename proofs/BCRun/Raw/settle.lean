import BCRun.CoreObj
import BCRun.Raw.stream
import BCRun.StatusUse
import BCRun.Step
import BCRun.Loop
import BCRun.Mark

set_option autoImplicit false

/-! `Core.settle`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def settle_sc : Scope := ⟨[n!"self", n!"fence", n!"ep", n!"pos", n!"cur"], [], [], Core_settle_around.imports⟩

/-- `self.settle(fence)` at Alice: the name is no longer outstanding, and nothing is pending. -/
theorem raw_settle (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (pos : Host.Spot)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808)
    (hb : ∀ z, w.store r = some z → z.dev.outstanding < 9223372036854775808) :
    Ends q s.txns (Host.Core.settle r pos) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_settle none y [.obj (.ref c), .obj (.inst .Fence [spotV pos])] [] s) := by
  refine of_tree Core_settle_same C (d + 4) .Core_settle none rfl y _ _ s settle_sc
    [n!"self", n!"fence"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_settle_src, Src.eval, Core_settle_body, h, eo, ec, oc]
  obtain ⟨ps, pg, pn⟩ := pos
  simp only [spotV, Host.Core.settle, tr]
  callee raw_stream q C (d + 1) _ s w r a n c h hq f e0 o0 .alice hl
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_status q C (d + 1) _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)
  intro v s1 x w1 h1 q1 ⟨⟨z0, i, kvs, hz0, hx, hv, hc, hi1, hi2, sv⟩, mk, p1⟩
  subst v x
  have sv := sv.outstanding
  simp only [strV] at sv
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  splits
  all_goals try (raises .raise, (PostM.mono (c := 2) p1 (by omega)))
  rename_i hg1 hg2
  piece Done.weaken (step_with (K := fun _ fl L' _ _ => fl = .go ∧ L' n!"ep" = some (.obj (.ref a.obj))) h1 q1 f1 e1 t1 (fun x => by have := hm x; omega)
    (by ev [h1, e1.obj]) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ hE => p1.next e1 hE (Nat.le_refl 2))
  rotate_left
  · intro _ fl L s4 w4 h4 q4 ⟨p4, _, _, ⟨hf, ha⟩, _, _⟩
    subst fl
    have p := p1.next e1 p4 (Nat.le_refl 2)
    obtain ⟨_, e4, _, _⟩ := p.ep
    have eo4 := e4.obj
    obtain ⟨kv4, ek4, _⟩ := e4.pend
    ev [h4, ha, eo4, ek4]
    returns (.pure _), ⟨rfl, p.clear⟩
  · intro z s3 zz st
    obtain ⟨h3, q3, f3, e3, hx⟩ := st.body f1 zz
    have hz : w1.store r = some z := zz.store
    clear st zz
    have eo3 := e3.obj; have ec3 := e3.conn; have fs3 := f3.store
    have b1 := e3.obj_lt; have b2 := e3.db_lt; have b3 := e3.pend_lt; have b4 := e3.obj_db; have b5 := e3.db_pend
    clear e0 o0 ep oc fs h hq f
    try simp only [tr]
    go
    op e5
    go
    have hd := mk.dev hz0 hz
    have ho : z.dev.outstanding = pn := by
      rw [hd]; unfold outOf at hg1
      split at hg1
      · exact absurd hg1 (by simp)
      · simp only [Option.some.injEq, Host.Spot.mk.injEq] at hg1; exact hg1.2.2
    have hb := hb z0 hz0
    rw [← hd, ho] at hb
    clear hd hz0 hg1 sv
    go
    returns (.bind (.done (by val [fs3, hx, ho])) (.pure _)), ⟨⟨by posts f3.putStore, fun x k => ?_⟩, rfl, ?_⟩
    · have := changed_field (·.dev.outstanding) (k.trans hx)
      dsimp only at *
      omega
    · simp only [bc]


end BCRun
