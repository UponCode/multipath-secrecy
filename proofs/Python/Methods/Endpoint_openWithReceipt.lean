import Python.Methods.EndpointLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- Python counts the checks left down in integers and stores the result as a natural number: the
translation's count, also from a row with none left. -/
theorem left_sub (a : Nat) : binSem .sub (enc a) (enc (1 : Nat)) = pure (enc ((a : Int) - 1)) := by
  simp only [enc_nat_def]
  rfl

theorem left_le (a : Nat) :
    cmpSem .le (enc ((a : Int) - 1)) (enc (0 : Nat)) = pure (decide (a - 1 ≤ 0)) := by
  rw [show (enc ((a : Int) - 1) : Val) = .int ((a : Int) - 1) from rfl,enc_nat_def]
  simp only [cmpSem]
  exact congrArg pure (decide_eq_decide.mpr (by omega))

set_option maxHeartbeats 4000000 in
/-- **`open_with_receipt` as Python runs it** gives the encoded result of the translation, from
every environment and every world. Python computes `left -= 1` on integers, the translation on
naturals. The leaf that writes the count stores it as a natural number, where SQLite stores -1
for a row with no check left; there `left <= 0` holds on both sides, and the row is deleted
before the transaction ends. -/
theorem Endpoint_openWithReceipt_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Ref) (tag : Bytes)
    (old_session : Nat)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act) :
    run meth gens ["self", "tag", "old_session"] (Endpoint_openWithReceiptAst C)
        [enc self, enc tag, enc old_session] =
      enc <$> Endpoint.openWithReceipt C self tag old_session := by
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Locals.set,Val.truthy,
    Endpoint_openWithReceiptAst,Endpoint.openWithReceipt,hg]
  refine bind_ext fun _ => ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine bind_ext fun _ => ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [step_keep _ ["self","state"] _ _ (by
    intro o
    cases o with
    | next L g => cases g <;> simp [Out.keep,Locals.keep]
    | ret v => simp [Out.keep])]
  refine step_bind_congr self _ _ (fun (q : Word ⊕ (Nat × Word)) => match q with
     | .inl v => Out.ret (enc v)
     | .inr (_, st) => Out.next (fun x => if x = "self" then some (Val.obj (Obj.ref self)) else
         if x = "state" then some (enc st) else none) none) _ _ ?_ ?_
  · simp only [map_bind]
    refine bind_ext fun _ => ?_
    refine bind_ext fun _ => ?_
    refine bind_ext fun row => ?_
    cases row with
    | none =>
      simp [Out.keep]
      all_goals py_close
    | some o =>
      simp [Out.keep,Locals.keep,Locals.set,left_sub,left_le]
      all_goals py_close
  · intro b
    rcases b with v | ⟨l, st⟩
    · simp
    · cases st <;> simp []

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
