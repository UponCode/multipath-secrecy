import Python.Ast
import Python.Worlds
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- Descends through two programs that agree on worlds where the role is Alice and the start
counter is within its cap. -/
syntax "eq_on" : tactic
macro_rules
  | `(tactic| eq_on) => `(tactic| first
    | (with_reducible refine eqOn_role _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_on)
    | (with_reducible refine eqOn_role_left _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_on)
    | (with_reducible refine eqOn_role_map_left _ Role.alice (fun _ h => by first | exact h | exact h.1) ?_
       simp only [eq_self_iff_true,↓reduceIte]; eq_on)
    | (with_reducible refine eqOn_starts _ (fun _ h => h.2) _ _ ?_
       intro x y hxy
       simp [hxy,ite_and_nest]
       all_goals py_close')
    | (with_reducible refine eqOn_bind_right (by still) (fun _ => ?_); eq_on)
    | (with_reducible refine eqOn_bind_map_right (by still) (fun _ => ?_); eq_on)
    | ((with_reducible refine eqOn_ite _ ?_ ?_) <;> eq_on)
    | (with_reducible refine eqOn_attr_left _ _ (fun _ => ?_); eq_on)
    | (split
       all_goals (rename_i hc; first | (simp at hc; done) | ((try simp only [hc,↓reduceIte,eq_self_iff_true]); eq_on)))
    | (simp <;> eq_on)
    | (apply eqOn_of_eq; (try simp); all_goals py_close))

set_option maxHeartbeats 4000000 in
theorem Core_status_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hc_Core_transition : ∀ (x0 : Ref), meth "Core.transition" [enc x0] = enc <$> Core.transition x0) :
    EqOn (fun w => RoleIs self .alice w ∧ StartsWithinCap self w) (run meth gens ["self"] (Core_statusAst C) [enc self])
      (enc <$> Core.status self) := by
  simp only [enc_ref] at hc_Core_transition
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_statusAst,Core.status,hg]
  rw [step_keep _ ["answers","ep","missing","pending","phase","self","starts_left"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine eqOn_bind_map (fun (q : Option Spot × Nat × Nat × Bool × Nat) => Out.next (fun x =>
      if x = "answers" then some (enc q.2.2.2.2) else if x = "ep" then some (enc self) else
      if x = "missing" then some (enc q.2.2.2.1) else if x = "pending" then some (enc q.1) else
      if x = "phase" then some (enc q.2.1) else if x = "self" then some (enc self) else
      if x = "starts_left" then some (enc q.2.2.1) else none) none) ?_
    (okInto_weaken (fun _ h => h.1) (okInto_step_role self self .alice (by still))) ?_
  · rw [← step_map]
    refine eqOn_step self ?_
    simp [Out.keep,Locals.keep,Locals.set,ite_and_nest]
    eq_on
  · intro b
    obtain ⟨p,ph,sl,mi,an⟩ := b
    cases p <;> simp [enc_status,hc_Core_transition] <;> eq_on

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

