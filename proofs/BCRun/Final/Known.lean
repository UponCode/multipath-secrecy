import BCRun.Final.Released
import Python.ReachBound
import BCRun.Raw.rotateIn
import BCRun.Raw.handOver
import BCRun.Raw.openWithReceipt
import BCRun.Raw.release
import BCRun.Loads

set_option autoImplicit false

/-!
What is known about a process that the translation has reached, in ANY surroundings, failures and lost processes included, and about
the worlds in the middle of `offer`, `rotate` and the constructor. These are the premises of the raw theorems that hold without a
condition on the surroundings; every one is a theorem here, none is assumed.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Bytes Crypto Command Loose Request Lv Tight Marks Tightly Zero Wild Nil pin)
namespace Final

section Worlds
variable {C : Crypto} {w : World}

theorem Reached.history {p : Host.Process} (h : Reached C p) : ∃ (b : Host.Execution.Boot) (cs : List Host.Execution.Call),
    p = (Host.Process.history C (Host.provisioned b.client b.purpose b.label b.limit b.starts b.sessions b.env) cs).1 := by
  obtain ⟨b, cs, rfl⟩ := h
  exact ⟨b, cs, by rw [Host.Execution.trace_history]; rfl⟩
theorem Reached.bounds {p : Host.Process} (h : Reached C p) : ∃ st, Host.Bounds p st := by
  obtain ⟨b, cs, rfl⟩ := h
  have go : ∀ (cs : List Host.Execution.Call) (p : Host.Process) (st : Host.State), Host.Bounds p st →
      ∃ st, Host.Bounds (Host.Execution.trace C p cs).1 st := by
    intro cs
    induction cs with
    | nil => exact fun p st h => ⟨st, h⟩
    | cons c cs ih =>
      intro p st h
      obtain ⟨st', k⟩ := h.next (C := C) c.1 c.2
      exact ih _ _ k
  obtain ⟨st, k⟩ := Host.Bounds.boot b
  exact go cs _ _ k

/-- The three bounds of the budget and the tries. -/
theorem Reached.bounded {p : Host.Process} (h : Reached C p) : Host.WorldBounded p.world := by
  obtain ⟨b, cs, rfl⟩ := h.history
  exact Host.history_world_bounded C b.client b.purpose b.label b.limit b.starts b.sessions b.env cs
/-- The widths of all byte strings that a store keeps. -/
theorem Reached.sized {p : Host.Process} (h : Reached C p) : Host.Sized C p.world := by
  obtain ⟨b, cs, rfl⟩ := h.history
  exact Host.history_sized C b.client b.purpose b.label b.limit b.starts b.sessions b.env cs
/-- The names of the blocks, the two positions, the tries, the places, the phases. -/
theorem Reached.tight {p : Host.Process} (h : Reached C p) : Tight (Zero (Host.sold p.world)) Wild p.world := h.bounds.choose_spec.tight
/-- A live controller holds the two handles of one epoch. -/
theorem Reached.wired (h : Reached C ⟨w, true⟩) : Host.Wired w := h.bounds.choose_spec.rep.2 rfl
theorem Reached.at_ (h : Reached C ⟨w, true⟩) : Tight (Zero (Host.sold w)) (Host.Solid.At w.ctl.depth) w :=
  h.tight.loose (fun _ => .refl _) fun _ => Host.At.of h.wired
/-- The start counter of a store is within the limit of a handle that still belongs to it. -/
theorem Reached.capFits {p : Host.Process} (h : Reached C p) (r : Ref) : Host.Py.CapFits r p.world := Host.Py.capFits_of_bounded h.bounded r
theorem Reached.answers {p : Host.Process} (h : Reached C p) (r : Ref) : ∀ z, p.world.store r = some z → z.dev.answers ≤ z.dev.answerCap :=
  fun z e => (h.bounded.1 r z e).2.1
theorem Reached.floor {p : Host.Process} (h : Reached C p) (r : Ref) : ∀ z, p.world.store r = some z → z.dev.floor < 9223372036854775808 :=
  fun z e => Nat.lt_trans (h.tight.store r z e).dev.floor (by decide)
theorem Reached.out {p : Host.Process} (h : Reached C p) (r : Ref) : ∀ z, p.world.store r = some z → z.dev.outstanding < 9223372036854775808 :=
  fun z e => by
    rcases (h.tight.store r z e).dev.out with k | ⟨_, _, k⟩
    · rw [k]; decide
    · exact Nat.lt_trans k (by decide)
/-- A store never releases `2^45` keys. -/
theorem Reached.released {p : Host.Process} (h : Reached C p) (r : Ref) : ∀ z, p.world.store r = some z → z.dev.released ≤ 35184372088832 := by
  intro z e
  obtain ⟨st, k⟩ := h.bounds
  have a := k.few r
  rw [k.rep.1.dev r, e] at a
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (16000 * Host.stock z.dev)) a) (by decide)
theorem Reached.room {p : Host.Process} (h : Reached C p) (r : Ref) : Room r 8000 p.world := fun z e => by
  have := h.released r z e; omega
theorem sound_of {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} (h : Tight κ θ w) : Sound w := ⟨h.policy, h.site⟩
theorem Reached.sound {p : Host.Process} (h : Reached C p) : Sound p.world := sound_of h.tight
end Worlds

/-! ### In the middle of a command -/

section Stages
variable {q : Prop} {C : Crypto} {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop} {w w1 : World} {D : Nat}

/-- What every returning run of a program leaves, one that returned has left. -/
theorem Gave.sat {α : Type} {t : HM α} {x : α} {Q : α → World → Prop} {E : World → Prop} (h : Gave q t x w w1) (k : Host.Sat t w Q E) :
    Q x w1 := by
  obtain ⟨_, _, r⟩ := h
  exact r.sat (k.mono (fun _ _ y => y) fun _ _ => trivial)
theorem Gave.tight {α : Type} {t : HM α} {x : α} {P : α → Prop} (h : Gave q t x w w1) (k : Tightly κ θ ρ t P)
    (a : Tight κ θ w) (b : Marks ρ w) : Tight κ θ w1 ∧ Marks ρ w1 ∧ P x := Gave.sat h (k.at_ a b)
/-- After the opening of an endpoint. -/
theorem Gave.opens {r : Ref} {n : Nat} (h : Gave q (Host.Core.open r n) () w w1) (low : Host.Solid.Low (κ r)) (a : Tight κ θ w)
    (b : Marks ρ w) : Tight κ θ w1 ∧ Marks (pin ρ r) w1 := Gave.sat h ((Host.Solid.coreOpen r n low).at_ a b)

/-- `Tight` at every stage of `offer` and `rotate`. -/
theorem Turn.tight {req : Loose Request} {p : Stage} (ua : Host.Solid.Up κ ⟨.alice, D⟩) (ub : Host.Solid.Up κ ⟨.bob, D⟩)
    (h : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w p w1) (a : Tight κ θ w) : Tight κ θ w1 := by
  have m : ∀ w, Marks Nil w := fun _ _ => nofun
  induction h with
  | asked k => exact (Gave.tight k (Host.Solid.authorize _) a (m _)).1
  | read _ k _ ih => exact (Gave.tight k (Host.Solid.step _ (Tightly.ask (P := fun _ => True) _ _ fun _ _ => trivial)) ih (m _)).1
  | offered _ k _ ih => exact (Gave.tight k (Host.Solid.offerRotation C _ ua) ih (m _)).1
  | waits _ k _ ih => exact (Gave.tight k (Host.Solid.status _) ih (m _)).1
  | freezes _ k _ k' ih => exact (Gave.tight k' (Host.Solid.prepare _ rfl) (Gave.tight k (Host.Solid.status _) ih (m _)).1 (m _)).1
  | taken _ k _ ih => exact (Gave.tight k (Host.Solid.takeRotation C _ _ ub) ih (m _)).1

/-- The premise `apart` of `raw_handOver` and `raw_takeOver`: a recorded place belongs to the next epoch. -/
theorem apart_of (h : Tight κ θ w) (r : Ref) : ∀ x o, w.store r = some x → x.dev.record = some o → o.place ≠ r := fun x o hx ho e => by
  have := (h.store r x hx).dev.place o ho
  rw [e] at this
  have := congrArg Ref.index this
  simp [Ref.next] at this
/-- The premise `left` of `raw_openWithReceipt`. -/
theorem left_of (h : Tight κ θ w) (r : Ref) : ∀ x o, w.store r = some x → x.dev.opening = some o → 1 ≤ o.left := fun x o hx ho =>
  ((h.store r x hx).dev.tries o ho).1
end Stages

end Final
end BCRun
