import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._select` as Python runs it agrees with the translation `Controller.select` in
every effect and outcome. Python's `_select` falls off its end and returns `None`, while the
translation returns the checked names; the Python value is therefore `None` on success. It
agrees on the worlds where the start counter of the controller's second handle is within its cap
if that handle is Alice's (the condition of `Core_status_sem` for the call of `status()` on it;
on a handle of Bob there is none). -/
theorem Controller_select_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (names : Loose (List (Loose Int)))
    (hc_status : StatusSpec meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun w => RoleIs w.ctl.b .alice w → StartsWithinCap w.ctl.b w)
      (run meth gens ["self", "names"] (Controller_selectAst C) [self, enc names])
      ((fun _ => Val.none) <$> Controller.select names) := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,
    Controller_selectAst,Controller.select,hg,step_map]
  refine eqOn_bind_right (still_blockNames _) fun ns => ?_
  refine eqOn_ctl _ fun b => ?_
  refine eqOn_status_state hc_status b
    (fun w h => cond_ctl (Φ := fun x w => RoleIs x .alice w → StartsWithinCap x w) Control.b b
      (fun _ h => h) w h) (fun s => ?_)
  by_cases h : s.state = .open <;> simp [h]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
