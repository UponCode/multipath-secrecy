import Python.Reachable
import HostRotate
import Python.Methods.Core_activate
import Python.CommandKeep
import Python.Methods.Controller_rotate
import Python.Methods.Core_takeRotation
set_option autoImplicit false

/-!
# The call trees of `rotate`, `offer` and `release` in `prog`

`Python.Program` composes the other commands. Here `Controller.rotate`, `Controller.offer` and
`Controller.release` run from their dumped bodies in the table `prog`, from every environment and
every world. Every function that these trees call runs its dumped body.

`rotate` activates the new store with `open_with_receipt`, whose `left -= 1` Python computes in
integers and the translation in naturals; the two agree from every world
(`Endpoint_openWithReceipt_sem`), and so does the tree of `rotate`
(`controller_rotate_composed`).

`offer` is decorated with `_guard` (`guardAst`) and `release` ends with `_publish(req.serial,
names)`: both call the dumped `_publish`, which agrees with the translation's on the worlds where
the policy row agrees with the controller memory and the serial (`PolicyAgrees`). `_authorize`
leaves the row so, and the rest of each body keeps it on every successful run (`Python.CommandKeep`),
the new store that `hand_over` writes included.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]
namespace Program
variable (C : Crypto) (n : Nat)

/-! ### The callees -/

/-- `Core._settled`, from every environment and every world: it reads the component `outstanding`
of the status, which Python computes as the translation does on every world (`StatusAt`). -/
theorem prog_settled_any (s : Ref) :
    (prog C (n+4)).1 "Core.settled" [enc s] = enc <$> Core.settled s := by
  rw [prog_fst,progTree_settled]
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,evalCmp,lookupM,Val.truthy,Core_settledAst,
    Core.settled]
  apply M.ext
  intro e w
  refine eqOn_statusAt_outstanding (P := fun _ => True) (prog_statusAt C n) s ?_ e w trivial
  intro t
  cases t.outstanding <;> simp [cmpSem,eqSem]

/-- `Core.issue_local`, from every environment and every world. -/
theorem prog_issueLocal_any (s : Ref) (blocks : Nat) :
    (prog C (n+5)).1 "Core.issueLocal" [enc s, enc blocks] = enc <$> Core.issueLocal s blocks := by
  rw [prog_fst,progTree_issueLocal]
  have hs := prog_settled_any C n
  have ht := prog_stream C (n+1)
  have hl := prog_localBatch C (n+2)
  have hg := prog_step C (n+2)
  simp only [enc_ref] at hs ht
  simp only [enc_ref,enc_list] at hl
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,bindNames,Locals.set,Val.truthy,
    Core_issueLocalAst,Core.issueLocal,ht,hl,hg,hs]
  simp [← step_map]

/-- `site_ledger.witness` as `_commit` calls it when `_publish` passes a list of names
(`witness_commit_names`). -/
theorem prog_witness_commit_names (pair epoch serial : Nat) (marks : Nat × Nat) (owner s pending : Nat)
    (names : List Nat) (label : Option Nat) :
    (prog C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool true, .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], enc pending,
      enc names, enc label] =
    enc <$> witness pair epoch serial marks true false owner false [s] pending names label := by
  rw [prog_fst,progTree_witness,witness_path_other]
  exact witness_commit_names C _ _ _ pair epoch serial marks owner s pending names label

/-- `Controller._commit` with a list of names, as `_publish` passes them on from `release`. -/
theorem prog_commit_names (v : Val) (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat)
    (names : List Nat) :
    (prog C (n+2)).1 "Controller.commit" [v, enc epoch, enc serial, enc marks, enc pending,
      enc names] = enc <$> Controller.commit epoch serial marks pending names := by
  rw [prog_fst,progTree_commit]
  exact Controller_commit_sem_list C _ _ v epoch serial marks pending names
    (fun pair owner s label =>
      prog_witness_commit_names C n pair epoch serial marks owner s pending names label)

/-- `Controller._publish(serial, names)` with a list of names, as `release` calls it, on the worlds
where the policy row agrees with the controller memory and the serial (`PolicyAgrees`). -/
theorem prog_publish_names (v : Val) (serial : Nat) (names : List Nat) :
    EqOn (PolicyAgrees serial) ((prog C (n+3)).1 "Controller.publish" [v, enc serial, enc names])
      (enc <$> Controller.publish serial names) := by
  rw [prog_fst,progTree_publish]
  exact Controller_publish_sem C _ _ v serial names (enc names) (prog_marksOf C (n+1))
    (prog_floor C (n+1) v) (prog_stage C n v)
    (fun epoch marks pending => prog_commit_names C n v epoch serial marks pending names)

/-- `Core.offer_rotation` with `again=False` and an anchor path that is not `None`, from every
environment and world. -/
theorem prog_offerRotation (a store : Ref) (anchor : Val) (hanchor : anchor ≠ .none) :
    (prog C (n+5)).1 "Core.offerRotation" [enc a, enc store, anchor, .bool false] =
      enc <$> Core.offerRotation C a store := by
  rw [prog_fst,progTree_offerRotation]
  have side := prog_side C (n+3)
  have rot := prog_rotationAllowed C (n+2)
  have st := prog_settled_any C n
  have hand := fun x y => prog_handOver C n x y anchor hanchor
  simp only [enc_ref] at side rot st hand
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalAnd,lookupM,bindNames,Locals.set,Val.truthy,
    Core_offerRotationAst,Core.offerRotation,side,rot,st,hand]

/-- `Core.take_rotation` with an anchor path that is not `None`, from every environment and world. -/
theorem prog_takeRotation (a : Ref) (t : Bytes) (store : Ref) (anchor : Val)
    (hanchor : anchor ≠ .none) :
    (prog C (n+5)).1 "Core.takeRotation" [enc a, enc t, enc store, anchor] =
      enc <$> Core.takeRotation C a t store := by
  rw [prog_fst,progTree_takeRotation]
  exact Core_takeRotation_sem C _ _ anchor a t store (prog_rotationAllowed C (n+2))
    (prog_side C (n+3)) (prog_statusAt C (n+1))
    (fun x1 x2 x3 => prog_takeOver C n x1 x2 x3 anchor hanchor)

/-- `Core.activate`, from every environment and every world. -/
theorem prog_activate (s : Ref) (receipt : Bytes) (old : Nat) :
    (prog C (n+4)).1 "Core.activate" [enc s, enc receipt, enc old] =
      enc <$> Core.activate C s receipt old := by
  rw [prog_fst,progTree_activate]
  exact Core_activate_sem C _ _ s receipt old (prog_side C (n+2)) (prog_openWithReceipt C n)

/-! ### `rotate` -/

/-- **The whole call tree of `Controller.rotate`** (`Controller_rotateAst`), run as Python with calls
at least six deep, gives the encoded result of the translation's `Controller.rotate`, for any
controller object, request and ticket, from every environment and every world. Every call of a
translated function runs as Python, except the `fromRaw` inside the leaf `Endpoint.reload`. -/
theorem controller_rotate_composed (v : Val) (r : Loose Request) (t : Loose Bytes) :
    (prog C (n+6)).1 "Controller.rotate" [v, enc r, enc t] =
      enc <$> Controller.rotate C r t := by
  rw [prog_fst,progTree_rotate]
  exact Controller_rotate_sem C _ _ v r t (prog_authorize_any C (n+1) v r)
    (prog_step C (n+3)) (fun x s => prog_offerRotation C n x s _ (by simp)) (prog_statusAt C (n+2))
    (prog_prepareRotation C (n+1)) (fun x t s => prog_takeRotation C n x t s _ (by simp))
    (controller_fail_composed C (n+2) v) (fun x => prog_coreOpen C n _ _ x 0)
    (prog_identities C (n+4)) (prog_resume C (n+1)) (prog_marksOf C (n+4)) (prog_stage C (n+3) v)
    (prog_commit C (n+3) v) (prog_activate C (n+1))

/-! ### `offer` -/

/-- The undecorated `Controller.offer`, from every environment and every world. -/
theorem prog_offerWrapped_any (v : Val) (r : Loose Request) :
    (prog C (n+6)).1 "Controller.offer.__wrapped__" [v, enc r] = enc <$> offerBody C r := by
  rw [prog_fst,progTree_offerWrapped]
  have au := prog_authorize_any C (n+1) v r
  have tk := fun a b => prog_offerRotation C n a b (.obj .other) (by simp)
  simp only [enc_ref] at tk
  simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
    Controller_offerAst,offerBody,au,tk]
  py_close

/-- **The whole call tree of `Controller.offer`**, its decorator `_guard` run as Python (`guardAst`)
with the dumped `_publish` after the body, gives the encoded result of the translation's
`Controller.offer`, for any controller object and request, from every environment and every
world, with calls at least seven deep.
`_publish` agrees because `_authorize` leaves the policy row agreeing with the serial and
`offer_rotation`, the store that `hand_over` provisions included, keeps it
(`okInto_offerBody`). -/
theorem controller_offer_composed (v : Val) (r : Loose Request) :
    (prog C (n+7)).1 "Controller.offer" [v, enc r] = enc <$> Controller.offer C r := by
  rw [prog_fst,progTree_controllerOffer,run_guardAst,offer_guard]
  exact M.ext fun e w => eqOn_guardAst (P := fun _ => True) enc enc r
    (eqOn_of_eq (prog_offerWrapped_any C n v r)) (okInto_offerBody C r)
    (prog_publish C (n+3) v (serialOf r)) e w trivial

/-! ### `release` -/

/-- `Controller._agree` as `release` calls it, with the fetched batch or `None`: `None` has no
fields, so the comparison raises, as the translation's `need` does. -/
theorem prog_agree_opt (issued : Batch) (fetched : Option Batch) :
    (prog C (n+1)).1 "Controller.agree" [enc issued, enc fetched] =
      (need fetched >>= fun f => enc <$> Controller.agree issued f) := by
  cases fetched with
  | none =>
    rw [prog_fst,progTree_agree]
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,lookupM,Controller_agreeAst,need,decM,
      Dec.dec]
  | some f => exact (prog_agree C n issued f).trans (by simp [need])

omit [Stop] in
/-- Names that pass `goodName` are natural numbers: their Python values are those of the names
the translation decodes. -/
theorem good_enc_names (xs : List (Loose Int)) (h : xs.all goodName = true) :
    xs.map enc = (xs.map nameOf).map enc := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.map_cons,List.map_cons,ih h.2]
    cases x with
    | other => cases h.1
    | val i =>
      have hi : 12 ≤ i ∧ i < (parentLimit : Int) := of_decide_eq_true h.1
      rw [enc_nat_def]
      change Val.int i :: _ = Val.int (i.toNat : Int) :: _
      rw [Int.toNat_of_nonneg (by omega)]

/-- The dumped body of `release` up to its `_publish`, run as Python in `prog` with calls at least
six deep, is `releaseBody`, then the call of `_publish` with the serial of the request and the
selected names, then the batch, from every environment and every world. -/
theorem prog_release_split (v : Val) (r : Loose Request) (xs : Loose (List (Loose Int))) :
    (prog C (n+6)).1 "Controller.release" [v, enc r, enc xs] =
      (releaseBody r xs >>= fun q =>
        (prog C (n+5)).1 "Controller.publish" [v, enc (serialOf r), enc q.2] >>= fun _ =>
          pure (enc q.1)) := by
  rw [prog_fst,progTree_release]
  have au := prog_authorize_any C (n+1) v r
  have se := controller_select_any C (n+1) v xs
  have fe := controller_fail_composed C (n+2) v
  have is := fun a l => prog_issueLocal_any C n a l
  have ft (a : Ref) (b : Batch) := (prog_fetchLocal C n a (requestOf b)).trans
    (by rw [fetchLocal_request])
  have ma := fun b ns => prog_matches C (n+4) v b ns
  have mb := fun (b : Batch) ns => prog_matches C (n+4) v (some b) ns
  have ag := fun i f => prog_agree_opt C (n+4) i f
  simp only [enc_list] at ma mb
  simp only [enc_ref] at is ft
  simp only [enc_some] at mb
  simp [run,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,
    Controller_releaseAst,releaseBody,au,se,fe,Controller.fail]
  apply bind_ext
  intro u
  cases xs with
  | other => simp [Controller.select,blockNames]
  | val xs =>
    simp only [Controller.select,blockNames,bind_assoc]
    split
    · rename_i h
      have he : enc (Loose.val xs) = Val.list ((xs.map nameOf).map enc) := by
        change Val.list (xs.map enc) = _
        rw [good_enc_names xs h.2.2]
      simp [he,is,ft,ma,mb,ag,-List.map_map]
      all_goals py_close
    · simp

/-- **The whole call tree of `Controller.release`** (`Controller_releaseAst`), run as Python with
calls at least six deep, gives the encoded result of the translation's `Controller.release`, for
any controller object, request and names, from every environment and every world.
`_publish(req.serial, names)` runs as Python after the body: it agrees with the translation's
because `_authorize` leaves the policy row agreeing with the serial and the rest of the body
keeps it on every successful run (`okInto_releaseBody`). `issued.request` is represented by
`requestOf issued`. -/
theorem controller_release_composed (v : Val) (r : Loose Request) (xs : Loose (List (Loose Int))) :
    (prog C (n+6)).1 "Controller.release" [v, enc r, enc xs] =
      enc <$> Controller.release r xs := by
  rw [prog_release_split,release_split]
  simp only [map_bind,map_pure]
  exact M.ext fun e w => eqOn_bind_ok (P := fun _ => True) (okInto_releaseBody r xs) (fun q =>
    eqOn_bind_map (Q := fun _ => True) enc (prog_publish_names C (n+2) v (serialOf r) q.2)
      (fun _ _ _ _ _ _ _ => trivial) fun _ => eqOn_of_eq rfl) e w trivial

end Program
end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
