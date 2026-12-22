import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem parseFrame_sem (C : Crypto) (meth : Methods) (gens : Gens) (frame : Bytes) (payload_size : Nat) :
    run meth gens ["frame", "payload_size"] (parseFrameAst C) [enc frame, enc payload_size] = enc <$> parseFrame frame payload_size := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,parseFrameAst,parseFrame]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
