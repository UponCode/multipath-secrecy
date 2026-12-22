import Python.StatusAny
import Python.Methods.ControllerLemmas
import Python.Methods.CoreLemmas
set_option autoImplicit false

/-!
Controller and core methods whose only world condition came from `status()` or from
`_authorize`, on every world. They read only the components `state` and `outstanding` of the
status dict, which `StatusAt` gives on every world, and they take `_authorize` (on every world,
`Controller_authorize_any`) and their other callees as equalities, except `_publish`, which is
taken on the worlds of `PolicyAgrees`. `settle` is here twice: for a `retire_pair` that is not
`True`, with no hypothesis about `revoke` (`Controller_settle_apply_any`), and for any
`retire_pair`, with `revoke` as a hypothesis (`Controller_settle_any`). For `receive`, `finish` and `recover_prefix`, which carry
the decorator `_guard`, the theorem is about the dumped body without the decorator against the
translation's body (`receiveBody` and the others); `Python.Guard` adds the decorator, run as
Python, and `Python.Reachable` composes both on `prog`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- The dumped body of `Controller.receive` (without its decorator `_guard`) as Python runs it,
with its calls run as Python. It gives the encoded result of the translation's body
(`receiveBody`) from every environment and every world, given that `_authorize` and
`Core.receive` are the translation's and that `status()` satisfies `StatusAt`. -/
theorem Controller_receive_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (frames : Loose (List (Loose Bytes)))
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_status : StatusAt meth)
    (hc_receive : ∀ (x : Ref) (f : Loose (List (Loose Bytes))),
      meth "Core.receive" [enc x, enc f] = enc <$> Core.receive C x f) :
    EqOn (fun _ => True)
      (run meth gens ["self", "req", "frames"] (Controller_receiveAst C)
        [self, enc req, enc frames])
      (enc <$> receiveBody C req frames) := by
  unfold receiveBody
  simp only [enc_ref] at hc_receive
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Controller_receiveAst,hc_receive]
  refine eqOn_bind_map (Q := fun _ => True) enc (eqOn_of_eq (hc_authorize self req))
    (fun _ _ _ _ _ _ _ => trivial) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_statusAt_state hc_status a (fun s => ?_)
  by_cases h : s.state = .closed <;> simp [h]

/-- The dumped body of `Controller.finish` (without its decorator `_guard`) as Python runs it,
with its calls run as Python. It gives the encoded result of the translation's body
(`finishBody`) from every environment and every world, given that `_authorize` and `Core.finish`
are the translation's. -/
theorem Controller_finish_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (ack : Loose Bytes)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_finish : ∀ (x : Ref) (y : Loose Bytes),
      meth "Core.finish" [enc x, enc y] = enc <$> Core.finish x y) :
    EqOn (fun _ => True)
      (run meth gens ["self", "req", "ack"] (Controller_finishAst C) [self, enc req, enc ack])
      (enc <$> finishBody req ack) := by
  unfold finishBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,Controller_finishAst]
  refine eqOn_bind_map (Q := fun _ => True) enc (eqOn_of_eq (hc_authorize self req))
    (fun _ _ _ _ _ _ _ => trivial) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  exact eqOn_of_eq (hc_finish a ack)

/-- The dumped body of `Controller.recover_prefix` (without its decorator `_guard`) as Python
runs it, with its calls run as Python. It gives the encoded result of the translation's body
(`recoverPrefixBody`) from every environment and every world, given that `_authorize` is the
translation's, that `status()` satisfies `StatusAt` and that `Endpoint._step` is
`Endpoint.step`. -/
theorem Controller_recoverPrefix_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_status : StatusAt meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun _ => True)
      (run meth gens ["self", "req"] (Controller_recoverPrefixAst C) [self, enc req])
      (enc <$> recoverPrefixBody req) := by
  unfold recoverPrefixBody
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
    Controller_recoverPrefixAst,hg]
  refine eqOn_bind_map (Q := fun _ => True) enc (eqOn_of_eq (hc_authorize self req))
    (fun _ _ _ _ _ _ _ => trivial) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_statusAt_outstanding hc_status a (fun st => ?_)
  rcases st.outstanding with _ | pos
  · simp [cmpSem,eqSem]
  · simp [cmpSem,eqSem]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    apply bind_ext; intro a
    apply bind_ext; intro p
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    apply bind_ext; intro b
    refine step_bind_congr _ _ _
      (fun t => match t with
        | .inl v => Out.ret (enc v)
        | .inr _ => Out.next ((Locals.set (fun x => if x = "self" then some self else
            if x = "req" then some (enc req) else none) "pos" (Val.obj (Obj.spot pos))).set
            "row" Val.none) none) _ _ ?_ ?_
    · simp
      apply bind_ext; intro c
      apply bind_ext; intro row
      cases row <;> simp
    · intro t
      cases t with
      | inl v => simp
      | inr u =>
        simp [Locals.set]
        apply bind_ext; intro d
        exact step_ret_congr _ _ _ _ (by simp)

/-- `Controller._select` as Python runs it agrees with the translation `Controller.select` in
every effect and outcome, from every environment and every world, given that `status()` satisfies
`StatusAt` and that `Endpoint._step` is `Endpoint.step`. Python's `_select` falls off its end and
returns `None`, while the translation returns the checked names; the Python value is therefore
`None` on success. -/
theorem Controller_select_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (names : Loose (List (Loose Int)))
    (hc_status : StatusAt meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun _ => True)
      (run meth gens ["self", "names"] (Controller_selectAst C) [self, enc names])
      ((fun _ => Val.none) <$> Controller.select names) := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,
    Controller_selectAst,Controller.select,hg,step_map]
  refine eqOn_bind_right (still_blockNames _) fun ns => ?_
  refine eqOn_ctl _ fun b => ?_
  refine eqOn_statusAt_state hc_status b (fun s => ?_)
  by_cases h : s.state = .open <;> simp [h]

/-- `Core.settle` as Python runs it gives the encoded result of the translation, from every
environment and every world, given that `_stream` is the translation's, that `status()` satisfies
`StatusAt` and that `Endpoint._step` is `Endpoint.step`. -/
theorem Core_settle_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (fence : Spot)
    (hc_Core_stream : ∀ (x0 : Ref) (x1 : Role), meth "Core.stream" [enc x0, enc x1] = enc <$> Core.stream x0 x1)
    (hc_status : StatusAt meth)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    EqOn (fun _ => True)
      (run meth gens ["self", "fence"] (Core_settleAst C) [enc self, enc fence])
      (enc <$> Core.settle self fence) := by
  simp only [enc_ref] at hc_Core_stream
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalOr,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,Core_settleAst,Core.settle,hc_Core_stream,hg]
  refine eqOn_bind_right (still_stream _ _) fun ep => ?_
  refine eqOn_statusAt_outstanding hc_status self (fun st => ?_)
  simp only [cmp_ne_spot_opt,pure_bind]
  by_cases h1 : st.outstanding = some fence <;> simp [h1]
  py_close
  all_goals (
    refine step_bind_bind_B _ _ _ _ _ ["ep"] ?_
      (fun _ => Out.next (fun x => if x = "ep" then some (.obj (.ref ep)) else none) none) ?_ ?_
    · intro o
      cases o with
      | next L g => simp [Out.keep,Locals.keep]
      | ret v => simp [Out.keep]
    · simp [Out.keep,Locals.keep,Locals.set]
    · intro a; simp)

/-- `Controller.settle` as Python runs it, for a `retire_pair` that is not `True`
(`retire_pair.is true = false`), gives `settleVal` of the translation's result from every
environment and every world, given that `_authorize`, `Core.fence` and `Core.settle` are the
translation's, that `status()` satisfies `StatusAt`, and that `_publish` (with the default
`names=()`) is the translation's on the worlds where the policy row agrees with the serial
(`PolicyAgrees`), which `_authorize` establishes (`authorize_agrees`). `position` is any Python
value that decodes to the caller's position `pos`. Python returns `None` after an application
settlement, where the translation returns `false` (`settleVal`). -/
theorem Controller_settle_apply_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (position : Val) (pos : Loose Position)
    (hpos : (Dec.dec position : Option (Loose Position)) = some pos) (retire_pair : Loose Bool)
    (hr : retire_pair.is true = false)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_status : StatusAt meth)
    (hc_fence : ∀ (x : Ref) (s : Spot), meth "Core.fence" [enc x, enc s] = enc <$> Core.fence x s)
    (hc_settle : ∀ (x : Ref) (s : Spot),
      meth "Core.settle" [enc x, enc s] = enc <$> Core.settle x s)
    (hc_publish : ∀ (s : Nat), EqOn (PolicyAgrees s)
      (meth "Controller.publish" [self, enc s, .tuple []]) (enc <$> Controller.publish s [])) :
    EqOn (fun _ => True)
      (run meth gens ["self", "req", "position", "retire_pair"] (Controller_settleAst C)
        [self, enc req, position, enc retire_pair])
      (settleVal <$> Controller.settle req pos retire_pair) := by
  have hd : (decM position : M (Loose Position)) = pure pos := by simp [decM,hpos]
  simp only [enc_ref,enc_spot] at hc_fence hc_settle
  unfold Controller.settle
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Controller_settleAst,hd,hr,hc_fence]
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) enc (eqOn_of_eq (hc_authorize self req))
    (okInto_of_eqOn enc (eqOn_of_eq (hc_authorize self req))
      (fun e w x e' w' _ hr => authorize_agrees req e w x e' w' trivial hr)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_statusAt_outstanding_on hc_status a
    (okInto_sig_pol (sigKeep_status a) (polKeep_status a) fun w v hs hp hw =>
      ⟨agrees_polSig hp hw.1,by rw [ctl_sig hs]; exact hw.2⟩)
    (fun st => ?_)
  simp only [decM_enc_simp,pure_bind]
  refine eqOn_bind_right (still_samePosition _ _) fun c => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ctl _ fun a1 => ?_
  refine eqOn_ctl _ fun b1 => ?_
  refine eqOn_bind_ok (Q := PolicyAgrees (serialOf req))
    (okInto_weaken (fun w h => h.1.1.1) (okInto_polKeep (polKeep_fence _ _) _)) fun f => ?_
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) enc (eqOn_of_eq (hc_settle a1 f))
    (okInto_of_eqOn enc (eqOn_of_eq (hc_settle a1 f)) (okInto_polKeep (polKeep_coreSettle a1 f) _))
    fun _ => ?_
  have hp := eqOn_map (fun _ => Val.none) (hc_publish (serialOf req))
  rw [Functor.map_map] at hp
  exact hp

/-- `Controller.settle` as Python runs it, both branches, for any `retire_pair`, gives `settleVal`
of the translation's result from every environment and every world, given that `_authorize`,
`Controller.revoke`, `Core.fence` and `Core.settle` are the translation's, that `status()`
satisfies `StatusAt`, and that `_publish` (with the default `names=()`) is the translation's on
the worlds where the policy row agrees with the serial (`PolicyAgrees`), which `_authorize`
establishes (`authorize_agrees`). `position` is any Python value that decodes to the caller's
position `pos`. Python returns the string `'retired'` after a retirement and `None` after an
application settlement, where the translation returns `true` and `false` (`settleVal`). -/
theorem Controller_settle_any (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (position : Val) (pos : Loose Position)
    (hpos : (Dec.dec position : Option (Loose Position)) = some pos) (retire_pair : Loose Bool)
    (hc_authorize : ∀ (v : Val) (r : Loose Request),
      meth "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r)
    (hc_revoke : meth "Controller.revoke" [self] = enc <$> Controller.revoke)
    (hc_status : StatusAt meth)
    (hc_fence : ∀ (x : Ref) (s : Spot), meth "Core.fence" [enc x, enc s] = enc <$> Core.fence x s)
    (hc_settle : ∀ (x : Ref) (s : Spot),
      meth "Core.settle" [enc x, enc s] = enc <$> Core.settle x s)
    (hc_publish : ∀ (s : Nat), EqOn (PolicyAgrees s)
      (meth "Controller.publish" [self, enc s, .tuple []]) (enc <$> Controller.publish s [])) :
    EqOn (fun _ => True)
      (run meth gens ["self", "req", "position", "retire_pair"] (Controller_settleAst C)
        [self, enc req, position, enc retire_pair])
      (settleVal <$> Controller.settle req pos retire_pair) := by
  have hd : (decM position : M (Loose Position)) = pure pos := by simp [decM,hpos]
  simp only [enc_ref,enc_spot] at hc_fence hc_settle
  unfold Controller.settle
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,
    Controller_settleAst,hd,hc_revoke,hc_fence]
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) enc (eqOn_of_eq (hc_authorize self req))
    (okInto_of_eqOn enc (eqOn_of_eq (hc_authorize self req))
      (fun e w x e' w' _ hr => authorize_agrees req e w x e' w' trivial hr)) fun _ => ?_
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_statusAt_outstanding_on hc_status a
    (okInto_sig_pol (sigKeep_status a) (polKeep_status a) fun w v hs hp hw =>
      ⟨agrees_polSig hp hw.1,by rw [ctl_sig hs]; exact hw.2⟩)
    (fun st => ?_)
  simp only [decM_enc_simp,pure_bind]
  refine eqOn_bind_right (still_samePosition _ _) fun c => ?_
  refine eqOn_ite _ (eqOn_of_eq (by py_close)) ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_ctl _ fun a1 => ?_
  refine eqOn_ctl _ fun b1 => ?_
  refine eqOn_bind_ok (Q := PolicyAgrees (serialOf req))
    (okInto_weaken (fun w h => h.1.1.1) (okInto_polKeep (polKeep_fence _ _) _)) fun f => ?_
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) enc (eqOn_of_eq (hc_settle a1 f))
    (okInto_of_eqOn enc (eqOn_of_eq (hc_settle a1 f)) (okInto_polKeep (polKeep_coreSettle a1 f) _))
    fun _ => ?_
  have hp := eqOn_map (fun _ => Val.none) (hc_publish (serialOf req))
  rw [Functor.map_map] at hp
  exact hp

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
