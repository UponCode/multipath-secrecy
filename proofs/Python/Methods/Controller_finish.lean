import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The dumped body of `Controller.finish` (without its decorator `_guard`) as Python runs it,
with its calls run as Python. It gives the encoded result of the translation's body
(`finishBody`) on worlds where the start counter of Alice's handle is within its cap (the
condition under which `_authorize` agrees). -/
theorem Controller_finish_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (ack : Loose Bytes)
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_finish : ∀ (x : Ref) (y : Loose Bytes),
      meth "Core.finish" [enc x, enc y] = enc <$> Core.finish x y) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self", "req", "ack"] (Controller_finishAst C) [self, enc req, enc ack])
      (enc <$> finishBody req ack) := by
  unfold finishBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_finishAst]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req)
      (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  exact eqOn_of_eq (hc_finish a ack)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
