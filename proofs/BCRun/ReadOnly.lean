import BCRun.Rolled

set_option autoImplicit false

/-! `status` and what is built on it write nothing but the mark: `OnlyRead`, for the callers of `hand_over` and `take_over`. -/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Part)

/-- What the translation has made true when it has returned. -/
theorem Ends.after {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St} {P : World → Prop}
    (h : Ends q txns t w u K E out) (a : ∀ x w' u', Runs q t w u (.ok x) w' u' → P w') :
    Ends q txns t w u (fun x v s w' => K x v s w' ∧ P w') E out := by
  rcases out with ⟨v | v, s⟩
  · exact h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, a _ _ _ r⟩

theorem Side.status {r : Ref} {w0 : World} : Holds (Side r w0) (Host.Core.status r) := by
  unfold Host.Core.status
  refine .bind (Side.step ?_) fun _ => ?_
  · repeat' first
      | exact Side.ask _ _ | exact Side.attr _ _ | exact .pure _ | refine .bind ?_ fun _ => ?_ | refine .ite ?_ ?_ | split
  · repeat' first
      | exact Side.attr _ _ | exact .pure _ | refine .bind ?_ fun _ => ?_ | refine .ite ?_ ?_ | split
theorem Side.settled {r : Ref} {w0 : World} : Holds (Side r w0) (Host.Core.settled r) := by
  unfold Host.Core.settled
  exact .bind (.bind Side.status fun _ => .pure _) fun _ => .ite .raise (.pure _)
theorem SameConf.status (r : Ref) : SameConf r (Host.Core.status r) := by
  unfold Host.Core.status
  refine .bind (.step r ?_) fun _ => ?_
  · repeat' first
      | exact SameConf.ask _ _ | exact SameConf.attr _ _ | exact SameConf.pure _ | refine SameConf.bind ?_ fun _ => ?_
      | refine SameConf.ite ?_ ?_ | split
  · repeat' first
      | exact SameConf.attr _ _ | exact SameConf.pure _ | refine SameConf.bind ?_ fun _ => ?_ | refine SameConf.ite ?_ ?_ | split
theorem SameConf.settled (r : Ref) : SameConf r (Host.Core.settled r) := by
  unfold Host.Core.settled
  exact .bind (.bind (SameConf.status r) fun _ => .pure _) fun _ => .ite .raise (.pure _)

/-- A method that returns, that has worked on the endpoint `r` only and that has moved only its mark there. -/
theorem Ends.reads {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply} {r : Ref}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St}
    (h : Ends q txns t w u K E out) (a : Holds (Side r w) t) (c : SameConf r t) (m : ∀ x v s w', K x v s w' → Marked r w w') :
    Ends q txns t w u (fun x v s w' => K x v s w' ∧ OnlyRead r w w') E out :=
  (h.after (P := fun w' => Side r w w' ∧ config (w'.handle r) = config (w.handle r))
    fun _ _ _ e => ⟨a.run e (.refl r w), c.run e nofun⟩).imp (fun _ _ _ _ k => ⟨k.1, k.2.1, k.2.2, (m _ _ _ _ k.1).store⟩) fun _ _ k => k
end BCRun
