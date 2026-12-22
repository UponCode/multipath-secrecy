import Python.Ast
import Python.Keep
set_option autoImplicit false

/-! The functions of the tree whose proof is the uniform one: unfold, rewrite, then split
on the tests that both sides make. -/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

theorem wireId_sem (C : Crypto) (meth : Methods) (gens : Gens) (name : Nat) :
    run meth gens ["name"] (wireIdAst C) [enc name] = enc <$> wireId name := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Val.truthy,wireIdAst,wireId]
  all_goals py_close

theorem children_sem (C : Crypto) (meth : Methods) (gens : Gens) (name : Nat) :
    run meth gens ["name"] (childrenAst C) [enc name] = enc <$> children name := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Val.truthy,childrenAst,children]
  all_goals py_close

theorem fromRaw_sem (C : Crypto) (meth : Methods) (gens : Gens) (cls : Val) (raw : Bytes) (block : Nat) (tag : Nat) :
    run meth gens ["cls", "raw", "block", "tag"] (fromRawAst C) [cls, enc raw, enc block, enc tag] = enc <$> fromRaw raw block tag := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Val.truthy,fromRawAst,fromRaw]
  all_goals py_close

theorem Endpoint_kept_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) :
    run meth gens ["self"] (Endpoint_keptAst C) [enc self] = enc <$> Endpoint.kept self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Val.truthy,Endpoint_keptAst,Endpoint.kept]
  all_goals py_close

theorem Endpoint_live_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hc_Endpoint_kept : ∀ (x0 : Ref), meth "Endpoint.kept" [enc x0] = enc <$> Endpoint.kept x0) :
    run meth gens ["self"] (Endpoint_liveAst C) [enc self] = enc <$> Endpoint.live self := by
  try simp only [enc_ref] at hc_Endpoint_kept
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Val.truthy,Endpoint_liveAst,Endpoint.live,hc_Endpoint_kept]
  all_goals py_close

theorem Endpoint_anchored_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) :
    run meth gens ["self"] (Endpoint_anchoredAst C) [enc self] = enc <$> Endpoint.anchored self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_anchoredAst,Endpoint.anchored]
  all_goals py_close

theorem Endpoint_writeAnchor_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) :
    run meth gens ["self"] (Endpoint_writeAnchorAst C) [enc self] = enc <$> Endpoint.writeAnchor self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_writeAnchorAst,Endpoint.writeAnchor]
  all_goals py_close

theorem Endpoint_spendStart_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) :
    run meth gens ["self"] (Endpoint_spendStartAst C) [enc self] = enc <$> Endpoint.spendStart self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Endpoint_spendStartAst,Endpoint.spendStart]
  all_goals py_close

theorem Endpoint_takeMask_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (name : Nat) :
    run meth gens ["self", "name"] (Endpoint_takeMaskAst C) [enc self, enc name] = enc <$> Endpoint.takeMask self name := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Endpoint_takeMaskAst,Endpoint.takeMask]
  all_goals py_close

theorem Endpoint_nextParent_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self"] (Endpoint_nextParentAst C) [enc self] = enc <$> Endpoint.nextParent self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Endpoint_nextParentAst,Endpoint.nextParent,hg,step_map]
  all_goals py_close

theorem Core_side_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (role : Role) :
    run meth gens ["self", "role"] (Core_sideAst C) [enc self, enc role] = enc <$> Core.side self role := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Val.truthy,Core_sideAst,Core.side]
  all_goals py_close

theorem Core_transition_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) :
    run meth gens ["self"] (Core_transitionAst C) [enc self] = enc <$> Core.transition self := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_transitionAst,Core.transition]
  all_goals py_close

theorem identities_sem (C : Crypto) (meth : Methods) (gens : Gens) (a : Ref) (b : Ref) (label : Nat) (depth : Nat) :
    run meth gens ["a", "b", "label", "depth"] (identitiesAst C) [enc a, enc b, enc label, enc depth] = enc <$> identities a b label depth := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,bindNames,Locals.set,loop,Val.truthy,each,identitiesAst,identities]
  all_goals py_close

theorem Controller_floor_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val) :
    run meth gens ["self"] (Controller_floorAst C) [self] = enc <$> Controller.floor := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,Controller_floorAst,Controller.floor]
  all_goals py_close

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
