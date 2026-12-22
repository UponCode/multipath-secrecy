import BCRun.Final.Clean
import BCRun.Final.Client
import BCRun.Final.History
import BCRun.Final.Rollover

set_option autoImplicit false

/-!
`Tidy` (Clean.lean) in the words of the exact theorems: in an undisturbed history no store waits under a staging name (`Still`), the place of
the next store is free at every command (`Free`), and the same holds at the later stages of `offer` and `rotate` (`rolls_of`). So the
exact theorems about histories need no condition on files.
-/
namespace BCRun
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Bytes Crypto Command Loose Request Undisturbed Tidy Smooth)
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Execution (Boot Call)
namespace Final

/-- No store waits under a staging name. -/
theorem still_of {p : Host.Process} (h : Tidy p.world) : Still p := h.clear.store
theorem next_free {w : World} (h : Tidy w) (r : Ref) : NextFree w r := by
  unfold NextFree Each
  split
  · rename_i s e
    refine ⟨fun n => ?_, fun _ => ⟨.inl (h.clear.anchor _), .inl (h.clear.store _)⟩⟩
    obtain ⟨⟨a, b, c, d⟩, i⟩ := h.free e n
    exact ⟨⟨a, b, c, d⟩, i _⟩
  · trivial
/-- **`Free` is no condition of an undisturbed history.** -/
theorem free_of {p : Host.Process} (h : Tidy p.world) (c : Command) : Free p c := by
  cases c <;> first | trivial | exact fun _ => next_free h _ | exact fun _ => ⟨next_free h _, next_free h _⟩

/-- Along an undisturbed history the condition of the exact theorems may be proved from what holds at a tidy process that the translation
has reached. `P` is for example `FitsStill`, and `k` then adds `Free` and that the command is not `settle`. -/
theorem quietly_of {C : Crypto} {P fit : Host.Process → Command → Prop} (cs : List Call) : ∀ {p : Host.Process}, Reached C p → Tidy p.world →
    (∀ x ∈ cs, Undisturbed x.2 ∧ ∀ p, Reached C p → Tidy p.world → P p x.1 → fit p x.1) → Along C P p cs → Quietly C fit p cs := by
  induction cs with
  | nil => exact fun _ _ _ _ => trivial
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    intro p r h k ⟨f, a⟩
    obtain ⟨st, g⟩ := r.bounds
    obtain ⟨u, k0⟩ := k _ (List.mem_cons_self ..)
    exact ⟨u, k0 p r h f, ih (r.next c e) (h.process C g.rep.2 c u) (fun y hy => k y (List.mem_cons_of_mem _ hy)) a⟩
/-- .. and a weaker condition is enough for the same. -/
theorem Quietly.tidy {C : Crypto} {fit fit' : Host.Process → Command → Prop}
    (k : ∀ p c, Reached C p → Tidy p.world → fit p c → fit' p c) (cs : List Call) : ∀ {p : Host.Process}, Reached C p → Tidy p.world →
      Quietly C fit p cs → Quietly C fit' p cs := by
  induction cs with
  | nil => exact fun _ _ _ => trivial
  | cons x cs ih =>
    obtain ⟨c, e⟩ := x
    intro p r h ⟨u, f, a⟩
    obtain ⟨st, g⟩ := r.bounds
    exact ⟨u, k p c r h f, ih (r.next c e) (h.process C g.rep.2 c u) a⟩
/-- **The numbers are enough.** Undisturbed commands whose numbers fit at every process of the history, and whose `settle` fences a block that
Bob has not accepted, satisfy the whole condition `Fine`: that the places are free is proved. The boot may have been disturbed. -/
theorem fine_boot {C : Crypto} (b : Boot) (cs : List Call) (u : ∀ x ∈ cs, Undisturbed x.2)
    (h : Along C (fun p c => Still p → Fits p c ∧ Settles p c) b.process cs) : Quietly C Fine b.process cs :=
  quietly_of cs (.boot C b) (Tidy.boot b)
    (fun x hx => ⟨u x hx, fun _ _ t f => ⟨(f (still_of t)).1, free_of t _, (f (still_of t)).2⟩⟩) h

/-- What an undisturbed piece of a command has returned with. -/
theorem _root_.BCRun.Gave.smooth {α : Type} {q : Prop} {t : HM α} {x : α} {w w1 : World} {Q : α → World → Prop} {E : World → Prop} (g : Gave q t x w w1) (hq : q)
    (h : Smooth t w Q E) : Q x w1 := by
  obtain ⟨u, u', p, c, hr, i⟩ := g
  have r := hr [] []
  rcases h.outcome (e := ⟨p ++ [], u.1, u.2, c ++ []⟩) ⟨by simpa using (i hq).1, by simpa using (i hq).2⟩ with ⟨a, e', v, k, _, z⟩ | ⟨e', v, k, _⟩
  · rw [r] at k; cases k; exact z
  · rw [r] at k; cases k
theorem _root_.BCRun.Gave.inert {α : Type} {q : Prop} {t : HM α} {x : α} {w w1 : World} (g : Gave q t x w w1) (hq : q) (i : Host.Inert t) (a : Host.Alive t)
    (h : Tidy w) : Tidy w1 := g.smooth hq (i.last a h)

section
variable {q : Prop} {C : Crypto} {req : Loose Request} {w w1 : World}

/-- **Every stage of `rotate` is tidy**, if the command has begun in a tidy world. -/
theorem _root_.BCRun.Turn.tidy {a b : Ref} {p : Stage} (t : Turn q C req a b a.next b.next w p w1) (hq : q) (h : Tidy w) : Tidy w1 := by
  induction t with
  | asked k => exact k.inert hq (Host.InertOf.Controller.authorize ..) (Host.AliveOf.Controller.authorize ..) h
  | read _ k _ ih => exact k.inert hq (Host.InertOf.Endpoint.step _ (Host.InertOf.Sql.ask ..)) (Host.AliveOf.Endpoint.step _ _ (Host.AliveOf.Sql.ask ..)) ih
  | offered _ k _ ih => exact k.smooth hq (ih.offerRotation C a)
  | waits _ k _ ih => exact k.inert hq (Host.InertOf.Core.status ..) (Host.AliveOf.Core.status ..) ih
  | freezes _ k _ k' ih =>
    exact k'.inert hq (Host.InertOf.Core.prepareRotation ..) (Host.AliveOf.Core.prepareRotation ..)
      (k.inert hq (Host.InertOf.Core.status ..) (Host.AliveOf.Core.status ..) ih)
  | taken _ k _ ih => exact k.smooth hq (ih.takeRotation C b _)
theorem authorized_tidy (g : Gave q (Host.Controller.authorize req) () w w1) (hq : q) (h : Tidy w) : Tidy w1 :=
  g.inert hq (Host.InertOf.Controller.authorize ..) (Host.AliveOf.Controller.authorize ..) h
/-- The opening of a store in the middle of `rotate`. -/
theorem opened_tidy {r : Ref} {n : Nat} (g : Gave q (Host.Core.open r n) () w w1) (hq : q) (h : Tidy w) : Tidy w1 :=
  g.inert hq (Host.InertOf.Core.open ..) (Host.AliveOf.Core.open ..) h

/-- The part of `Rolls` that is not about files: the numbers of the next session and the width of the data keys. -/
def Numbers (w : World) (r : Ref) : Prop := ∀ x, w.store r = some x → x.dev.record = none →
  (w.handle r).depth + 1 < (w.handle r).sessionCap →
  Allotted ((w.handle r).label + 1) ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap ∧
    x.dev.checkCap < 9223372036854775808 ∧ x.dev.answerCap < 9223372036854775808 ∧ ∀ c ∈ x.dev.chunks, c.2.length = 1040

/-- **`Rolls` without a condition on files.** What is left are the numbers and the width of the data keys. -/
theorem rolls_of (h : Tidy w) (r : Ref) (num : Numbers w r) : Rolls w r r.next := by
  refine ⟨fun x o _ _ => ⟨.inl (h.clear.anchor _), .inl (h.clear.store _)⟩, fun x hx nr l => ?_⟩
  obtain ⟨⟨a, b, c, d⟩, i⟩ := h.free hx nr
  obtain ⟨n1, n2, n3, n4⟩ := num x hx nr l
  exact ⟨⟨a, b, c, d⟩, Host.Ref.next_ne r, i _, n1, n2, n3, n4⟩

/-- The two rollovers of `rotate`, in the form of `TurnFits.hand` and `TurnFits.take`: only the numbers are left. -/
theorem hand_of {D : Nat} {t : Bytes} (g : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.read t) w1) (hq : q) (h : Tidy w)
    (num : Numbers w1 ⟨.alice, D⟩) : Rolls w1 ⟨.alice, D⟩ ⟨.alice, D + 1⟩ := rolls_of (Turn.tidy (a := ⟨.alice, D⟩) (b := ⟨.bob, D⟩) g hq h) _ num
theorem take_of {D : Nat} {t : Bytes} (g : Turn q C req ⟨.alice, D⟩ ⟨.bob, D⟩ ⟨.alice, D + 1⟩ ⟨.bob, D + 1⟩ w (.ready t) w1) (hq : q) (h : Tidy w)
    (num : Numbers w1 ⟨.bob, D⟩) : Rolls w1 ⟨.bob, D⟩ ⟨.bob, D + 1⟩ := rolls_of (Turn.tidy (a := ⟨.alice, D⟩) (b := ⟨.bob, D⟩) g hq h) _ num
/-- .. and the one of `offer`. -/
theorem offer_of {D : Nat} (g : Gave q (Host.Controller.authorize req) () w w1) (hq : q) (h : Tidy w) (num : Numbers w1 ⟨.alice, D⟩) :
    Rolls w1 ⟨.alice, D⟩ ⟨.alice, D + 1⟩ := rolls_of (authorized_tidy g hq h) _ num
end
end Final
end BCRun
