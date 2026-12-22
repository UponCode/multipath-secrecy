import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- `Controller._publish` as Python runs it agrees with the translation `Controller.publish` on the
worlds where the policy row agrees with the controller memory and the serial (`PolicyAgrees`),
for any Python value `nv` of `names` (Python passes it on to `_commit` unread; callers pass a list
or the default `()`). Python reads the row, tests `row[0] != self._pair` and
`row[3:6] != (self._depth, serial, 0)` and only then calls `self._floor()`; the translation calls
`Controller.floor` before the test. When the row does not agree, both raise, but the translation
has made the three accesses of `Controller.floor` first, so the environment (and, on a lost
process, the outcome) differ: the condition cannot be dropped. -/
theorem Controller_publish_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (serial : Nat) (names : List Nat) (nv : Val)
    (hc_marks : ∀ (a b : Ref), meth "marksOf" [enc a, enc b] = enc <$> marksOf a b)
    (hc_floor : meth "Controller.floor" [self] = enc <$> Controller.floor)
    (hc_stage : meth "Controller.stage" [self] = enc <$> Controller.stage)
    (hc_commit : ∀ (epoch : Nat) (marks : Nat × Nat) (pending : Nat),
      meth "Controller.commit" [self, enc epoch, enc serial, enc marks, enc pending, nv] =
      enc <$> Controller.commit epoch serial marks pending names) :
    EqOn (PolicyAgrees serial)
      (run meth gens ["self", "serial", "names"] (Controller_publishAst C) [self, enc serial, nv])
      (enc <$> Controller.publish serial names) := by
  simp only [enc_ref] at hc_marks
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalCmp,lookupM,bindNames,Locals.set,
    Controller_publishAst,Controller.publish,hc_marks,hc_stage,hc_floor,slice_policy_epoch]
  refine eqOn_ctl _ fun a => ?_
  refine eqOn_ctl _ fun b => ?_
  refine eqOn_bind_right (by unfold marksOf; still) fun marks => ?_
  rw [transaction_keep _ ["marks","names","pending","self","serial"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine eqOn_transaction_bind_congr _ _ _
    (fun pending => Out.next (fun x => if x = "marks" then some (enc marks) else
      if x = "names" then some nv else
      if x = "pending" then some (enc pending) else
      if x = "self" then some self else
      if x = "serial" then some (enc serial) else none) none) _ _ ?_ ?_
  · simp only [map_bind]
    refine eqOn_bind_post still_policy_read (okPost_policy_read _) fun row => ?_
    refine eqOn_ctl _ fun p => ?_
    refine eqOn_cases (F := row.pair = p) (fun w h => by
      obtain ⟨⟨⟨⟨hp,_⟩,_⟩,hr⟩,hc⟩ := h
      exact (hp row hr).1.trans hc) fun e1 => ?_
    simp only [e1,↓reduceIte,map_bind]
    refine eqOn_ctl _ fun d => ?_
    refine eqOn_cases (F := row.epoch = d ∧ row.serial = serial ∧ row.revoked = false)
      (fun w h => by
        obtain ⟨⟨⟨⟨⟨hp,_⟩,_⟩,hr⟩,_⟩,hd⟩ := h
        obtain ⟨_,h2,h3,h4⟩ := hp row hr
        exact ⟨h2.trans hd,h3,h4⟩) fun ⟨e2,e3,e4⟩ => ?_
    refine eqOn_of_eq ?_
    simp [e2,e3,e4,cmpSem,eqSem,eqSem.eqSeq,enc_nat_def]
    py_close
    all_goals simp [Out.keep,Locals.keep,Locals.set]
  · intro pending
    simp [hc_commit]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
