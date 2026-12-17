import StreamRules

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Publication

/-!
A serial site ledger for one registered pair. Open claims are linearized
by the registry transaction. Owner identities are supplied, not generated,
by the model. A newer epoch starts its own device mark spaces.
-/

structure Point where
  epoch : Nat
  serial : Nat
  sender : Nat
  receiver : Nat

structure Site where
  point : Point
  owner : Nat
  revoked : Bool

def Ahead (p q : Point) : Prop :=
  p.epoch ≤ q.epoch ∧ p.serial ≤ q.serial ∧
  (p.epoch = q.epoch → p.sender ≤ q.sender ∧ p.receiver ≤ q.receiver)

theorem refl (p : Point) : Ahead p p := by simp [Ahead]

theorem trans {x y z : Point} (xy : Ahead x y) (yz : Ahead y z) : Ahead x z := by
  refine ⟨Nat.le_trans xy.1 yz.1,Nat.le_trans xy.2.1 yz.2.1,?_⟩
  intro eq
  have xy' := xy.1
  have yz' := yz.1
  have a := xy.2.2 (by omega)
  have b := yz.2.2 (by omega)
  exact ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2 b.2⟩

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem positive (p : Prop) [Decidable p] : 0 < bit p ↔ p := by
  by_cases h : p <;> simp [bit,h]

def accepts (s : Site) (id : Nat) (p : Point) (claim : Bool) : Bool :=
  let old := s.point
  let v : Dispatch.Inputs := ⟨s.revoked.toNat,bit (claim = true ∨ s.owner = id),
    bit (old.epoch ≤ p.epoch),bit (old.serial ≤ p.serial),
    bit (old.epoch ≠ p.epoch ∨ (old.sender ≤ p.sender ∧ old.receiver ≤ p.receiver))⟩
  decide (Dispatch.evaluate v (Dispatch.lower Dispatch.publishDecision) = 1)

theorem authorization (s : Site) (id : Nat) (p : Point) (claim : Bool) :
    accepts s id p claim = true ↔
      s.revoked = false ∧ (claim = true ∨ s.owner = id) ∧ Ahead s.point p := by
  simp only [accepts,decide_eq_true_eq,Dispatch.publish_exact,positive,Ahead]
  cases h : s.revoked <;> by_cases eq : s.point.epoch = p.epoch <;> simp [eq]

inductive Operation where
  | claim (owner : Nat) (point : Point)
  | publish (owner : Nat) (point : Point)
  | revoke
  | interrupted

def update (s : Site) : Operation → Site
  | .claim id p => if accepts s id p true then {s with owner := id} else s
  | .publish id p => if accepts s id p false then {s with point := p} else s
  | .revoke => {s with revoked := true}
  | .interrupted => s

theorem advances (s : Site) (op : Operation) : Ahead s.point (update s op).point := by
  cases op with
  | interrupted | revoke => exact refl _
  | claim id p => simp only [update]; split <;> exact refl _
  | publish id p =>
    simp only [update]
    split
    next h => exact ((authorization s id p false).mp h).2.2
    next => exact refl _

theorem monotone (s : Site) (ops : List Operation) :
    Ahead s.point (ops.foldl update s).point := by
  induction ops generalizing s with
  | nil => exact refl _
  | cons op ops ih => exact trans (advances s op) (ih _)

theorem revoked_stays (s : Site) (off : s.revoked = true) (ops : List Operation) :
    ops.foldl update s = s := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have h : update s op = s := by
      cases op with
      | revoke => cases s; simp_all [update]
      | interrupted => rfl
      | claim id p =>
        have no : accepts s id p true ≠ true := fun a => by
          have t := ((authorization s id p true).mp a).1
          simp [off] at t
        simp [update,no]
      | publish id p =>
        have no : accepts s id p false ≠ true := fun a => by
          have t := ((authorization s id p false).mp a).1
          simp [off] at t
        simp [update,no]
    simp [h,ih]

theorem overtaken (s : Site) (old fresh : Nat) (x y : Point)
    (different : fresh ≠ old) (ok : accepts s fresh x true = true) :
    accepts (update s (.claim fresh x)) old y false ≠ true := by
  intro bad
  have h := ((authorization _ _ _ _).mp bad).2.1
  simp [update,ok,different] at h

/-- Once a site update is durable, no earlier serial can pass, even after
an arbitrary sequence of owner changes, rotations and interruptions. -/
theorem no_earlier (s : Site) (ops : List Operation) (id : Nat) (p : Point)
    (older : p.serial < s.point.serial) (claim : Bool) :
    accepts (ops.foldl update s) id p claim ≠ true := by
  intro ok
  have h := ((authorization _ _ _ _).mp ok).2.2.2.1
  exact (Nat.not_le_of_lt older) (Nat.le_trans (monotone s ops).2.1 h)

/-- Local revocation is durable before site notification. Only the
notification is allowed to fail in this model. -/
structure Pair where
  disabled : Bool
  site : Site

def retire (p : Pair) (available : Bool) : Pair :=
  ⟨true, if available then update p.site .revoke else p.site⟩

def allowed (p : Pair) (id : Nat) (x : Point) : Bool :=
  !p.disabled && accepts p.site id x false

theorem local_first (p : Pair) (available : Bool) (id : Nat) (x : Point) :
    allowed (retire p available) id x = false ∧
    (retire (retire p available) true).site.revoked = true := by
  simp [retire,allowed,update]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Publication
