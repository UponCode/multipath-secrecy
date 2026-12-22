import Python.Ast
import Python.Keep
set_option autoImplicit false

/-!
Helper lemmas for the translation-validation theorems of the Core methods `fence`, `finish`,
`issueLocal`, `fetchLocal`, `open`, `prepareRotation`, `offerRotation`, `receive`, `resume`,
`settle` and `takeRotation` (files `Python/Methods/Core_*.lean`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

variable [Stop] in
/-- A caller argument that should be bytes, read back. -/
@[simp] theorem decM_loose_bytes_B (a : Loose Bytes) : (decM (enc a) : M (Loose Bytes)) = pure a := by
  cases a <;> rfl

theorem mapM_dec_loose_bytes_B : ∀ xs : List (Loose Bytes),
    (xs.map enc).mapM (Dec.dec (α := Loose Bytes)) = some xs
  | [] => rfl
  | x :: xs => by
    have hx : (Dec.dec (enc x) : Option (Loose Bytes)) = some x := by cases x <;> rfl
    simp [List.mapM_cons,hx,mapM_dec_loose_bytes_B xs]

variable [Stop] in
/-- The `routes` argument of `Core.receive`, read back. -/
@[simp] theorem decM_loose_frames_B (a : Loose (List (Loose Bytes))) :
    (decM (enc a) : M (Loose (List (Loose Bytes)))) = pure a := by
  cases a with
  | other => rfl
  | val xs =>
    have h : (Dec.dec (enc (Loose.val xs)) : Option (Loose (List (Loose Bytes)))) =
        ((xs.map enc).mapM (Dec.dec (α := Loose Bytes))).map Loose.val := rfl
    simp only [decM,h,mapM_dec_loose_bytes_B]
    rfl

variable [Stop] in
/-- A local batch read back gives the batch. -/
@[simp] theorem decM_batch_B (b : Batch) : (decM (enc b) : M Batch) = pure b := by
  obtain ⟨l,g,n,i,k⟩ := b
  have h : (Dec.dec (enc (Batch.mk l g n i k)) : Option Batch) =
      ((Dec.dec (enc l) : Option Nat).bind fun l' =>
        (Dec.dec (enc g) : Option Nat).bind fun g' =>
        (Dec.dec (enc n) : Option (List Nat)).bind fun n' =>
        (Dec.dec (enc i) : Option (List KeyId)).bind fun i' =>
        (Dec.dec (enc k) : Option (List Bytes)).bind fun k' =>
        some (Batch.mk l' g' n' i' k')) := rfl
  simp only [decM,h,Round.round,Option.bind_some]

@[simp] theorem enc_bool_fun_B : (enc : Bool → Val) = Val.bool := rfl

/-- A `with ep._step()` block that ends the function: its value is what the body returns. -/
theorem step_value_B {α : Type} (r : Ref) (X : M Out) (Y : M α) (f : α → Val)
    (h : Out.value <$> X = f <$> Y) : Out.value <$> Endpoint.step r X = f <$> Endpoint.step r Y := by
  rw [← step_map,← step_map,h]

/-- A `with ep._step()` block followed by statements that read only the locals `N`, where the
translation maps the result of the step by `f`. -/
theorem step_bind_map_B {α β : Type} (r : Ref) (X : M Out) (Y : M α) (K : Out → M β) (f : α → β)
    (N : List String) (hK : ∀ o, K (Out.keep N o) = K o) (g : α → Out)
    (hX : Out.keep N <$> X = g <$> Y) (hg : ∀ a, K (g a) = pure (f a)) :
    (Endpoint.step r X >>= K) = f <$> Endpoint.step r Y := by
  rw [step_keep r N X K hK,hX,step_map,bind_map_left]
  rw [← bind_pure_comp]
  exact congrArg _ (funext hg)

/-- The same, where the translation continues with `K'` after the step. -/
theorem step_bind_bind_B {α β : Type} (r : Ref) (X : M Out) (Y : M α) (K : Out → M β)
    (K' : α → M β) (N : List String) (hK : ∀ o, K (Out.keep N o) = K o) (g : α → Out)
    (hX : Out.keep N <$> X = g <$> Y) (hg : ∀ a, K (g a) = K' a) :
    (Endpoint.step r X >>= K) = (Endpoint.step r Y >>= K') := by
  rw [step_keep r N X K hK,hX,step_map,bind_map_left]
  exact congrArg _ (funext hg)

/-- A pure continuation after `try ... except BaseException: ...; raise` moves into its body. -/
theorem cleanup_map_B {α β : Type} (f : α → β) (b : M α) (h : M Unit) :
    f <$> cleanup b h = cleanup (f <$> b) h := by
  apply M.ext; intro e w
  rw [map_run]
  unfold cleanup
  rw [map_run]
  rcases b e w with ⟨_|_|_,e',w'⟩ <;> simp only
  rcases h e' w' with ⟨_|_|_,_,_⟩ <;> rfl

theorem cleanup_bind_pure_B {α : Type} (b : M α) (h : M Unit) :
    (cleanup b h >>= fun a => pure a) = cleanup b h := bind_pure _

theorem cleanup_congr_B {α : Type} {b b' : M α} {h h' : M Unit} (hb : b = b') (hh : h = h') :
    cleanup b h = cleanup b' h' := by rw [hb,hh]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
