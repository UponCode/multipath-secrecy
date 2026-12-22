import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The dumped body of `Controller.receive` (without its decorator `_guard`) as Python runs it,
with its calls run as Python. It gives the encoded result of the translation's body
(`receiveBody`) on worlds where the start counter of Alice's handle is within its cap (the
condition under which `_authorize` agrees, which `_authorize` keeps for the call of `status()` on
Alice's handle). -/
theorem Controller_receive_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (frames : Loose (List (Loose Bytes)))
    (hc_authorize : ∀ (v : Val) (r : Loose Request), EqOn (fun w => StartsWithinCap w.ctl.a w)
      (meth "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r))
    (hc_status : StatusSpec meth)
    (hc_receive : ∀ (x : Ref) (f : Loose (List (Loose Bytes))),
      meth "Core.receive" [enc x, enc f] = enc <$> Core.receive C x f) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      (run meth gens ["self", "req", "frames"] (Controller_receiveAst C)
        [self, enc req, enc frames])
      (enc <$> receiveBody C req frames) := by
  unfold receiveBody
  simp only [enc_ref] at hc_receive
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Controller_receiveAst,hc_receive]
  refine eqOn_bind_map (Q := fun w => StartsWithinCap w.ctl.a w) enc (hc_authorize self req)
    (okInto_of_eqOn enc (hc_authorize self req)
      (okInto_of_sigKeep (sigKeep_authorize req) bySig_starts_ctl)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_status_state hc_status a
    (fun w h _ => cond_ctl (Φ := StartsWithinCap) Control.a a (fun _ h => h) w h) (fun s => ?_)
  by_cases h : s.state = .closed <;> simp [h]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
