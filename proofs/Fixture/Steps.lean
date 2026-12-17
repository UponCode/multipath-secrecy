import Fixture.Slices
set_option autoImplicit false

/-!
Frames for the step lemmas: the places of later epochs are empty (`Far`, `EmptyAt`, `FarC`),
the revocation snapshot, the batch of an epoch, and `adv_one`, which composes one command of
the fixed client with the rest of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

theorem ref_far (q : Ref) (r : Role) (e : Nat) (h : e + 2 ≤ q.index) : (q = ⟨r,e⟩) = False := by
  simp only [eq_iff_iff, iff_false]; intro x; subst x; simp only at h; omega
theorem ref_far' (q : Ref) (r : Role) (e : Nat) (h : e + 2 ≤ q.index) : (q = ⟨r,e+1⟩) = False := by
  simp only [eq_iff_iff, iff_false]; intro x; subst x; simp only at h; omega

/-- Places from epoch e+2 on, with their handles, are untouched and empty. -/
def Far (e : Nat) (p : Process) : Prop :=
  ∀ q : Ref, e+2 ≤ q.index → p.world.store q = none ∧ p.world.staged q = none ∧
    p.world.anchor q = none ∧ p.world.stagedAnchor q = none ∧ p.world.handle q = Handle.blank

/-- The places of epoch i are empty and its handles hold nothing. -/
def EmptyAt (i : Nat) (p : Process) : Prop :=
  p.world.store ⟨.alice,i⟩ = none ∧ p.world.staged ⟨.alice,i⟩ = none ∧
  p.world.anchor ⟨.alice,i⟩ = none ∧ p.world.stagedAnchor ⟨.alice,i⟩ = none ∧
  p.world.handle ⟨.alice,i⟩ = Handle.blank ∧
  p.world.store ⟨.bob,i⟩ = none ∧ p.world.staged ⟨.bob,i⟩ = none ∧
  p.world.anchor ⟨.bob,i⟩ = none ∧ p.world.stagedAnchor ⟨.bob,i⟩ = none ∧
  p.world.handle ⟨.bob,i⟩ = Handle.blank

/-- The places of the epochs after the next one, up to the last one the fixture can name. -/
def FarC : Nat → Process → Prop
  | 0, p => EmptyAt 2 p ∧ EmptyAt 3 p ∧ EmptyAt 4 p ∧ EmptyAt 5 p
  | 1, p => EmptyAt 3 p ∧ EmptyAt 4 p ∧ EmptyAt 5 p
  | 2, p => EmptyAt 4 p ∧ EmptyAt 5 p
  | _, p => EmptyAt 5 p

/-- Controller.revoke: the policy row, the registry row and the controller are disabled. -/
def revokedS (s : Snap) : Snap :=
  let pol := s.pol.map fun p => { p with revoked := true }
  let site := s.site.map fun r => { r with revoked := true }
  let ctl := s.ctl.map fun c => { c with disabled := true }
  { s with pol := pol, site := site, ctl := ctl }

/-- The batch of names 12 and 13 of epoch e, from the blocks of words x4 and x5. -/
def batchAt (e : Nat) (x4 x5 : Bytes) : Batch :=
  ⟨24+e,e,[12,13],keyIds (24+e) [12,13],
    pieces (Spec.cut (slice x4 0 1088)).chunk ++ pieces (Spec.cut (slice x5 0 1088)).chunk⟩

/-- One command of the fixed client, by the driver's own choice. -/
theorem adv_one (q : Dispatch.Cursor) (w : List Bytes) (ws : List (List Bytes)) (c : Command)
    (hq : q.halted = false) (hc : Dispatch.Fixture.command q.shown = some c) :
    Dispatch.advance Dispatch.Fixture.fixed q (w :: ws) =
      Dispatch.advance Dispatch.Fixture.fixed
        ⟨(q.proc.next C6 c (envAt (q.shown.length+1) w)).1,
          q.shown ++ [(q.proc.next C6 c (envAt (q.shown.length+1) w)).2],false⟩ ws := by
  simp [Dispatch.advance,hq,Dispatch.driver,Dispatch.Fixture.fixed,hc,envAt]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
