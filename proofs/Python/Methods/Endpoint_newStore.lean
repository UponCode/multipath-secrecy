import Python.Methods.provision
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- **`Endpoint._new_store` as Python runs it** gives the translation, from every environment and
world, for an anchor path that is not `None` and an `opening` that is `None` or the tuple
`(key, masks, old_session)`, given that `provision` is the translation's on the values passed:
the staging name of the new store (`Slot.staged`), and for the attributes of the store that is
rotated the facts of the profile: the direction `"alice-to-bob"`, the placeholder of `PILOT_6`,
`strict=True`, `status=False`, `whole_batches=True`, `stream=True` and `managed=True`. -/
theorem Endpoint_newStore_sem (C : Crypto) (meth : Methods) (gens : Gens) (anchor : Val)
    (hanchor : anchor ≠ .none) (self new_store : Ref) (seed : Bytes) (label : Nat)
    (opening : Option (Bytes × Bytes × Nat))
    (hc_provision : ∀ (role : Role) (checks answers depth starts cap : Nat),
      meth "provision" [enc (Slot.staged new_store), enc role, enc seed, .str "alice-to-bob",
        .obj .other, enc label, enc checks, enc answers, .obj .other, .bool true, .bool false,
        openingVal opening, enc depth, .bool true, enc starts, enc cap, .bool true, .bool true] =
      enc <$> provision (.staged new_store) role seed label checks answers (openingRow opening)
        depth starts cap) :
    run meth gens ["self", "new_store", "new_anchor", "seed", "label", "opening"]
      (Endpoint_newStoreAst C) [enc self, enc new_store, anchor, enc seed, enc label,
        openingVal opening] =
      enc <$> Endpoint.newStore self new_store seed label (openingRow opening) := by
  simp only [enc_bytes] at hc_provision
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Locals.set,
    Endpoint_newStoreAst,Endpoint.newStore,cmp_is_some _ hanchor]
  refine bind_ext fun limits => ?_
  obtain ⟨x,y⟩ := limits
  simp [itemAt,hc_provision]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
