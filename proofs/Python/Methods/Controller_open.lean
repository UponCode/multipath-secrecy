import Python.Methods.ControllerLemmas
set_option autoImplicit false

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

set_option maxHeartbeats 4000000 in
/-- `Controller.__init__` as Python runs it agrees with the translation `Controller.open` from
every environment and world. `_publish(serial)` is called on the worlds where the policy row
agrees with the controller memory and the serial (`PolicyAgrees`, the condition of
`Controller_publish_sem`): `__init__` has read that row, checked its pair and that it is not
revoked, and set the pair and the epoch of the controller memory from it; the steps in between
(`witness`, `Core(...)`, the reads) keep the policy. The
keyword-only `registry` is bound (the dump reads it only through refusal leaves). The two calls of
`site_ledger.witness` are specified with the values Python passes: the registry path is the
placeholder `.obj .other`; for `revoke=True` the defaults `owner=None`, `successor=None` and the
empty tuples; for the claim `expected=self._history()` as returned by `_history`. `_publish` is
called with the default `names=()`, the empty tuple. The constructors
`Core(*_files(root, depth, role), minimum=marks[i])` run `Core.__init__` as Python on the handle of
the files, with the store path (that handle) and the anchor path (the placeholder `.obj .other`). -/
theorem Controller_open_sem (C : Crypto) (meth : Methods) (gens : Gens) (self root registry : Val)
    (pair : Loose Nat)
    (hc_floor : meth "Controller.floor" [self] = enc <$> Controller.floor)
    (hc_history : meth "Controller.history" [self] = enc <$> Controller.history)
    (hc_close : meth "Controller.close" [self] = enc <$> Controller.close)
    (hc_publish : ∀ (s : Nat), EqOn (PolicyAgrees s)
      (meth "Controller.publish" [self, enc s, .tuple []]) (enc <$> Controller.publish s []))
    (hc_coreOpen : ∀ (store anchor : Val) (s : Ref) (m : Nat),
      meth "Core.open" [enc s, store, anchor, enc m] = enc <$> Core.open s m)
    (hc_identities : ∀ (a b : Ref) (label depth : Nat),
      meth "identities" [enc a, enc b, enc label, enc depth] = enc <$> identities a b label depth)
    (hc_witness_revoke : ∀ (p d s : Nat) (m : Nat × Nat),
      meth "witness" [.obj .other, enc p, enc d, enc s, enc m, .bool false, .bool true, .none,
        .bool false, .tuple [], .none, .tuple [], .none] =
      enc <$> witness p d s m false true 0 false [] 0 [] none)
    (hc_witness_claim : ∀ (p d s : Nat) (m : Nat × Nat) (o : Nat) (h : List Nat),
      meth "witness" [.obj .other, enc p, enc d, enc s, enc m, .bool false, .bool false,
        enc (OwnerId.of o),
        .bool true, enc h, .none, .tuple [], .none] =
      enc <$> witness p d s m false false o true h 0 [] none) :
    EqOn (fun _ => True) (run meth gens ["self", "root", "pair", "registry"] (Controller_openAst C)
      [self, root, enc pair, registry]) (enc <$> Controller.open pair) := by
  simp only [enc_ref] at hc_identities hc_coreOpen
  simp only [enc_list] at hc_witness_claim
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,
    Controller_openAst,Controller.open,hc_floor,hc_history,hc_close,hc_identities,
    hc_witness_revoke,hc_witness_claim,cleanup_map,hc_coreOpen]
  refine eqOn_bind_right (still_look _) fun _ => ?_
  refine eqOn_cleanup _ ?_
  refine eqOn_bind_right (still_look _) fun _ => ?_
  refine eqOn_bind_post still_policy_read (okPost_policy_read _) fun p => ?_
  refine eqOn_bind_right (still_loose_need _) fun pr => ?_
  refine eqOn_ite' _ (fun hpr => ?_) (fun _ => eqOn_of_eq rfl)
  refine eqOn_bind_right (still_look _) fun _ => ?_
  refine eqOn_bind_right (still_look _) fun _ => ?_
  refine eqOn_bind_right still_floor fun f => ?_
  refine eqOn_ite' _ (fun _ => eqOn_of_eq rfl) (fun hrev => ?_)
  refine eqOn_weaken (P' := fun w => w.policy = some p) (fun w h => h.2) ?_
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still still_token) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still (still_self _)) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still still_history) p) fun _ => ?_
  refine eqOn_bind_okAll (witness_isSome _ _ _ _ _ _ _ _ _ _ _)
    (okInto_policy_some (polKeep_witness _ _ _ _ _ _ _ _ _ _ _ _) p) fun o ho => ?_
  obtain ⟨stamp,rfl⟩ := Option.isSome_iff_exists.1 ho
  simp only [knownM,need,pure_bind]
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_coreOpen _ _) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_coreOpen _ _) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_setSelf _ p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still (still_self _)) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still (still_self _)) p) fun _ => ?_
  refine eqOn_bind_ok (okInto_policy_some (polKeep_of_still (still_identities _ _ _ _)) p)
    fun _ => ?_
  refine eqOn_ite' _ (fun _ => ?_) (fun _ => eqOn_of_eq rfl)
  refine eqOn_bind_ok (okInto_setSelf_agrees p pr hpr hrev _ fun _ => ⟨rfl,rfl⟩) fun _ => ?_
  have hp := eqOn_map (fun _ => Val.none) (hc_publish p.serial)
  rw [Functor.map_map] at hp
  exact hp

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
