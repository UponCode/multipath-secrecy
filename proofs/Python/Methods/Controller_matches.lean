import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- Two lists of encoded values are equal when the encoding of their elements is one-to-one. -/
theorem eqSeq_enc {α : Type} [Enc α] [DecidableEq α]
    (h : ∀ a b : α, eqSem (enc a) (enc b) = decide (a = b)) :
    ∀ xs ys : List α, eqSem.eqSeq (xs.map enc) (ys.map enc) = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons,eqSem.eqSeq,h,eqSeq_enc h xs ys]
    by_cases hx : x = y <;> by_cases hs : xs = ys <;> simp [hx,hs]

theorem eqSem_nat (a b : Nat) : eqSem (enc a) (enc b) = decide (a = b) := by
  simp only [enc_nat_def,eqSem]
  by_cases h : a = b <;> simp [h] <;> omega

theorem eqSem_keyId (a b : KeyId) : eqSem (enc a) (enc b) = decide (a = b) := by
  obtain ⟨l,n,j⟩ := a
  obtain ⟨m,k,i⟩ := b
  simp only [enc_prod,eqSem,eqSem.eqSeq,eqSem_nat]
  by_cases h1 : l = m <;> by_cases h2 : n = k <;> by_cases h3 : j = i <;> simp [h1,h2,h3]

variable [Stop] in
/-- `==` on two lists of key identifiers. -/
theorem cmp_eq_keyIds (xs ys : List KeyId) :
    cmpSem .eq (.list (xs.map enc)) (.list (ys.map enc)) = pure (decide (xs = ys)) := by
  simp only [cmpSem,eqSem,eqSeq_enc eqSem_keyId,Val.plain,Val.numBytes,plainSeq_enc,numBytesSeq_enc,Bool.and_self,Bool.not_false,↓reduceIte]

variable [Stop] in
/-- `Controller._matches` as Python runs it gives the encoded result of the translation, for `None`
or a batch and a list of names, from every environment and world. A value that is not a
`LocalBatch` is `None` here, and the type tests of the fields are the leaves `false`. -/
theorem Controller_matches_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (batch : Option Batch) (names : List Nat) :
    run meth gens ["self", "batch", "names"] (Controller_matchesAst C)
      [self, enc batch, enc names] = enc <$> Controller.matches batch names := by
  cases batch with
  | none =>
    have h : (decM .none : M (Option Batch)) = pure none := rfl
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,lookupM,Controller_matchesAst,
      Controller.matches,h]
  | some b =>
    have h : (decM (enc b) : M (Option Batch)) = pure (some b) := by
      rw [decM,show (Dec.dec (enc b) : Option (Option Batch)) =
        (Dec.dec (enc b) : Option Batch).map some from rfl,Round.round]; rfl
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalOr,evalAnd,evalCmp,lookupM,bindNames,Locals.set,
      Controller_matchesAst,Controller.matches,h,requestOf,cmp_eq_keyIds]
    py_close
    all_goals
      refine congrArg (· <$> _) (funext fun a => ?_)
      split
      · split <;> simp [*]
      · simp [*]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
