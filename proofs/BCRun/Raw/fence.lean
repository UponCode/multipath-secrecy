import BCRun.CoreObj
import BCRun.Raw.stream
import BCRun.Raw.active
import BCRun.Step
import BCRun.Loop
import BCRun.Aside

set_option autoImplicit false

/-! `Core.fence`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def fence_sc : Scope := ⟨[n!"self", n!"attempt", n!"ep", n!"floor"], [], [], Core_fence_around.imports⟩

/-- `Core.fence` with `ch` in the place of the free decision about the change count (`stepAs`). -/
def fenceAs (ch : HM Bool) (self : Ref) (attempt : Host.Spot) : HM Host.Spot := do
  let ep ← Host.Core.stream self .bob
  let _ ← Host.Core.active self
  let t6 ← Host.attr ep Host.Handle.label
  let t8 ← (if (decide (attempt.session ≠ t6)) then pure true else
    do
        let t7 ← Host.attr ep Host.Handle.depth
        pure (decide (attempt.generation ≠ t7)))
  if (t8 || (!(decide (8 ≤ attempt.name) && decide (attempt.name < Host.parentLimit)))) then do
    Host.raise
  else do
    let _ ← stepAs ch ep (do
        let floor ← Host.Sql.ask ep Host.Device.floor
        let _ ← Host.Sql.setDev ep fun d => {d with floor := (Host.rule Dispatch.fenceDecisionTree floor attempt.name 0 0 0)}
        pure ())
    pure attempt

theorem fence_as (r : Ref) (attempt : Host.Spot) : Host.Core.fence r attempt = fenceAs Host.choice r attempt := by
  unfold Host.Core.fence fenceAs
  simp only [step_eq]

theorem own_stepAs {α : Type} {ch : HM Bool} {r : Ref} {b : HM α} (hc : Host.Aside r ch) (h : Host.Aside r b) : Host.Aside r (stepAs ch r b) := by
  have row : Host.Aside r (Host.access fun w => (w.store r).map (·, w)) := .find fun w => w.store r
  unfold stepAs stepBody; asidely
theorem own_fenceAs {ch : HM Bool} {r : Ref} (hc : Host.Aside r ch) (x : Host.Spot) : Host.Aside r (fenceAs ch r x) := by
  unfold fenceAs
  refine Host.Own.bindStream _ _ (.bind (Host.Own.active _) fun _ => .bind (.attr _ _) fun _ => .bind (by asidely) fun _ =>
    .ite .raise (.bind (own_stepAs hc (by asidely)) fun _ => .pure _))

/-- `self.fence(attempt)` at Bob: every name up to that of the attempt is excluded. The statement counts as a change of the row even if the row
gets its old value. So where the floor is not below the name, `ch` has to say "the count has moved" (`hch`). -/
theorem raw_fenceAs (ch : HM Bool) (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (attempt : Host.Spot)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808)
    (hb : ∀ z, w.store r = some z → z.dev.floor < 9223372036854775808)
    (hch : ∀ z, w.store r = some z → attempt.name ≤ z.dev.floor → ∀ w u, Runs q ch w u (.ok true) w u) :
    Ends q s.txns (fenceAs ch r attempt) w (supply s.env)
      (fun x v s' w' => v = .obj (.inst .Fence [spotV attempt]) ∧ x = attempt ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_fence none y [.obj (.ref c), spotV attempt] [] s) := by
  refine of_tree Core_fence_same C (d + 4) .Core_fence none rfl y _ _ s fence_sc
    [n!"self", n!"attempt"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e; have o0 := o
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  have fs := f.store
  ev [Core_fence_src, Src.eval, Core_fence_body, h, eo, ec, oc]
  simp only [fenceAs, tr, fence_max]
  callee raw_stream q C (d + 1) _ s w r a n c h hq f e0 o0 .bob hl
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hrole⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_active q C d _ s w r a n c h hq f e0 o0 ht (fun x => by have := hm x; omega)
  intro v s1 _ w1 h1 q1 ⟨hv, ha, mk, p1⟩
  onward p1, e1 f1 fs1
  have o1 := o0.grow p1.grow
  have oc1 := o1.cell
  have t1 : s1.txns.lookup a.db = none := by rw [p1.grow.txns]; exact ht
  have m1 := p1.mark
  rw [← p1.grow.txns]
  subst v
  simp only [spotV]
  splits
  all_goals try (raises .raise, (PostM.mono (c := 2) p1 (by omega)))
  rename_i hg1 hg2 hg3 hg4
  piece Done.weaken (step_withAs ch (K := fun _ fl L' _ _ => fl = .go ∧ L' n!"attempt" = some (spotV attempt)) h1 q1 f1 e1 t1 (fun x => by have := hm x; omega)
    (by ev [h1, e1.obj]) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ hE => p1.next e1 hE (Nat.le_refl 2))
  rotate_left
  · intro _ fl L s4 w4 h4 q4 ⟨p4, _, _, ⟨hf, ha⟩, _, _⟩
    subst fl
    have p := p1.next e1 p4 (Nat.le_refl 2)
    simp only [spotV] at ha
    ev [h4, ha]
    returns (.pure _), ⟨by simp only [hg1, hg2], rfl, p⟩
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
    obtain ⟨z0, hz0, _⟩ := ha hrole
    have hd := mk.dev hz0 hz
    have hb := hb z0 hz0
    have hch := hch z0 hz0
    rw [← hd] at hb hch
    clear hd hz0
    tr1 [fs3, hx]
    op e6
    go
    returns (.bind (.done (by val [fs3, hx])) (.pure _)), ⟨⟨by posts f3.putStore, fun m hm k => ?_⟩, rfl, ?_⟩
    · have := changed_field (·.dev.floor) (k.trans hx)
      dsimp only at this
      intro w' u'
      rw [decide_eq_true]
      · exact hch (by omega) w' u'
      · simp [bc] at hm
        omega
    · simp only [bc, spotV, hg1, hg2]

/-- The same against the translation. The condition `hf`: the statement changes the row. Without `hf` the mark moves in Python and not in the
undisturbed translation. A reachable state violates it: Bob has accepted the name and the acknowledgement is lost, or an earlier `settle` has fenced it. For that case there is
`raw_fenceAs` with `pure true`. -/
theorem raw_fence (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (attempt : Host.Spot)
    (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 2 < 9223372036854775808)
    (hb : ∀ z, w.store r = some z → z.dev.floor < 9223372036854775808)
    (hf : q → ∀ z, w.store r = some z → z.dev.floor < attempt.name) :
    Ends q s.txns (Host.Core.fence r attempt) w (supply s.env)
      (fun x v s' w' => v = .obj (.inst .Fence [spotV attempt]) ∧ x = attempt ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 5) .Core_fence none y [.obj (.ref c), spotV attempt] [] s) := by
  rw [fence_as]
  exact raw_fenceAs _ q C d y s w r a n c h hq f e o attempt ht hl hm hb
    fun z hz l _ _ => .choice _ fun k => absurd (hf k z hz) (Nat.not_lt.mpr l)

end BCRun
