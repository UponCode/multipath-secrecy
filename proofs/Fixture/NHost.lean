import Fixture.NEpoch
import Fixture.NEpochL
import Fixture.NBoot
import Fixture.SimStep
set_option autoImplicit false

/-!
Every host epoch of the fixed client on a pair with an admissible session cap `n`, from the
boundary `startN n e` (`hostRunN`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch

/-- The released pairs before epoch `e`: names 12 and 13 of every earlier epoch, newest first. -/
def spentN : Nat → List (Nat × Nat)
  | 0 => []
  | e+1 => (e,12) :: (e,13) :: spentN e

def iaOf : Nat → Nat | 0 => 2 | e+1 => 32*(23*e+21)+1
def ibOf : Nat → Nat | 0 => 3 | e+1 => 32*(23*e+22)+1
def priorOf : Nat → Nat | 0 => 1 | e+1 => 32*(23*e+21)+2
def pendOf : Nat → Nat | 0 => 4 | e+1 => 32*(23*e+22)+2
def ownOf : Nat → Nat | 0 => 0 | e+1 => 32*(23*e+1)+1
def markAt : Nat → Nat | 0 => 1 | _+1 => 2

/-- The boundary of epoch `e` of the fixed client on a pair with session cap `n`. -/
def startN (n e : Nat) (s : Bytes) : Snap :=
  boundG n e s (iaOf e) (ibOf e) (priorOf e) (pendOf e) (ownOf e) (markAt e) (spentN e)

example (s : Bytes) : startN 4 0 s = startSnap 0 s := rfl
example (s : Bytes) : startN 4 1 s = startSnap 1 s := rfl
example (s : Bytes) : startN 4 2 s = startSnap 2 s := rfl
example (s : Bytes) : startN 4 3 s = startSnap 3 s := rfl

/-- What the controller shows during epoch `e` of the fixed client of `n` epochs. -/
def hostOutsN (n e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) : List (Option Shown) :=
  [none] ++ tripOuts s 8 x0 ++ tripOuts s 9 x1 ++ tripOuts s 10 x2 ++ tripOuts s 11 x3 ++
    tripOuts s 12 x4 ++ tripOuts s 13 x5 ++ [some (.batch (batchAt e x4 x5))] ++
    (if e + 1 < n then
      [some (.document (tick s (24+e) (Spec.cut (slice x3 0 1088)).chunk)),some (.epoch (e+1))]
      else [none,none]) ++ [none]

/-- Every place from index `e + 2` on is empty. -/
def FarN (e : Nat) (p : Process) : Prop := ∀ i, e + 2 ≤ i → EmptyAt i p

/-- The admissible session caps of the fixed client: at least one epoch, and
`21 (n - 1) + 23 < 2^63`. This keeps every request serial of the run (at most `21 (n - 1) + 19`)
below `2^63`, the bound the controller checks on each request; the controller's own bound has
the same largest `n`. In the model (empty registry, constants of `bootN`), provisioning
accepts every such cap (`boot_okN`). -/
def Adm (n : Nat) : Prop := 1 ≤ n ∧ 21 * n + 2 < 2^63

/-- One host epoch `e` of the fixed client of `n` epochs, from its boundary. -/
def HostRunN (n e : Nat) : Prop :=
  ∀ (seed x0 x1 x2 x3 x4 x5 : Bytes), seed.length = 2272 → x0.length = 2192 →
    x1.length = 2192 → x2.length = 2192 → x3.length = 2192 → x4.length = 2192 →
    x5.length = 2192 →
    ∀ (p : Process) (pre : List (Option Shown)), pre.length = 23*e →
    Desc e (startN n e seed) p → FarN e p →
    ∃ p', Dispatch.advance (Dispatch.Fixture.fixedN n) ⟨p,pre,false⟩
        (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) =
        ⟨p',pre ++ hostOutsN n e seed x0 x1 x2 x3 x4 x5,false⟩ ∧
      (e + 1 < n → Desc (e+1) (startN n (e+1) (nextSeed x0 x1 x2)) p' ∧ FarN (e+1) p')

theorem spent_lt : ∀ e, ∀ q ∈ spentN e, q.1 < e
  | 0, _, h => by simp [spentN] at h
  | e+1, q, h => by
    simp only [spentN,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (spent_lt e q h)

theorem ia_ne (e : Nat) : iaOf e ≠ 0 := by cases e <;> simp [iaOf]
theorem ib_ne (e : Nat) : ibOf e ≠ 0 := by cases e <;> simp [ibOf]
theorem pend_lt (e : Nat) : pendOf e < 32*(23*e+1) := by cases e <;> simp [pendOf] <;> omega

theorem cursor_eq {p p' : Process} {s s' : List (Option Shown)} {b b' : Bool}
    (h : (⟨p,s,b⟩ : Dispatch.Cursor) = ⟨p',s',b'⟩) : p = p' := by
  cases h; rfl

/-- Every epoch `e < n` of the fixed client on a pair with an admissible session cap `n`
behaves as `HostRunN` states. -/
theorem hostRunN (n e : Nat) (adm : Adm n) (hen : e < n) : HostRunN n e := by
  intro seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre d f
  have he : 21 * e + 23 < 2^63 := by unfold Adm at adm; omega
  have f2 := f (e+2) (Nat.le_refl _)
  have hi2 : e + 2 ≤ e + 2 := Nat.le_refl _
  by_cases hr : e + 1 < n
  · obtain ⟨p',adv,d',a',_⟩ := epochR n e (e+2) (iaOf e) (ibOf e) (priorOf e) (pendOf e)
      (ownOf e) (markAt e) (spentN e) seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre he hr
      (ia_ne e) (ib_ne e) hi2 (pend_lt e) (spent_lt e) d f2 f2
    refine ⟨p',?_,fun _ => ⟨?_,?_⟩⟩
    · rw [adv]
      unfold hostOutsN
      rw [ite_eq_left hr]
      rfl
    · exact bndG n e (iaOf e) (ibOf e) (priorOf e) (pendOf e) (ownOf e) (markAt e) (spentN e)
        seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p' he hr d' a'
    · intro i hi
      obtain ⟨p'',adv',_,_,bi⟩ := epochR n e i (iaOf e) (ibOf e) (priorOf e) (pendOf e)
        (ownOf e) (markAt e) (spentN e) seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre he hr
        (ia_ne e) (ib_ne e) (by omega) (pend_lt e) (spent_lt e) d f2 (f i (by omega))
      rw [adv] at adv'
      rw [cursor_eq adv']
      exact bi
  · have hl : e + 1 = n := by omega
    obtain ⟨p',adv,_,_,_⟩ := epochL n e (e+2) (iaOf e) (ibOf e) (priorOf e) (pendOf e)
      (ownOf e) (markAt e) (spentN e) seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p pre hpre he hl
      (ia_ne e) (ib_ne e) hi2 (pend_lt e) (spent_lt e) d f2 f2
    refine ⟨p',?_,fun h => absurd h hr⟩
    rw [adv]
    unfold hostOutsN
    rw [ite_eq_right hr]
    rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
