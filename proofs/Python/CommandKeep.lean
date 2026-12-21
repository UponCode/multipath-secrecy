import Python.Guard
import Python.Methods.CoreLemmas
import Python.Methods.EndpointLemmas
set_option autoImplicit false

/-!
What `offer` and `release` keep between `_authorize` and `_publish`: the policy row, and the pair
and the epoch of the controller memory (`PolKeep`). For `offer` this covers the endpoint handoff
`Endpoint.handOver` with the new store that it provisions; for `release`, `_select`, `issue_local`
and `fetch_local`. So a successful run of either body ends in a world where the policy row agrees
with the serial of the request (`okInto_offerBody`, `okInto_releaseBody`), the condition of
`_publish` (`Controller_publish_sem`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! ### Writing a new store -/

theorem polKeep_newCreate (s : Slot) : PolKeep (New.create s) := by
  cases s <;> unfold New.create <;> refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  · exact polKeep_ite _ (polKeep_of_still still_raise) (polKeep_of_still (still_pure _))
  · exact polKeep_ite _ (polKeep_of_still still_raise) (polKeep_durable _ fun _ => rfl)

theorem polKeep_newTables (s : Slot) : PolKeep (New.tables s) := by
  cases s <;> (simp only [New.tables]; refine polKeep_access _ ?_; intro w a v h; cases h; rfl)

theorem polKeep_newInsert (s : Slot) (f : Store → Store) : PolKeep (New.insert s f) := by
  cases s with
  | final r =>
    apply polKeep_access
    intro w a v h
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨_,_,_,rfl⟩ := h
    rfl
  | staged r =>
    apply polKeep_access
    intro w a v h
    split at h
    · cases h; rfl
    · cases h

theorem polKeep_newAnchor (s : Slot) (i : Nat) : PolKeep (New.anchor s i) := by
  cases s <;> exact polKeep_bind (polKeep_durable _ fun _ => rfl) fun _ =>
    polKeep_durable _ fun _ => rfl

theorem polKeep_newRemove (s : Slot) : PolKeep (New.remove s) := by
  cases s <;> exact polKeep_durable _ fun _ => rfl

theorem polKeep_provision (path : Slot) (role : Role) (seed : Bytes)
    (session checks answers : Nat) (opening : Option Opening) (depth starts cap : Nat) :
    PolKeep (provision path role seed session checks answers opening depth starts cap) := by
  unfold provision mayRefuse
  have ins := fun f => polKeep_newInsert path f
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  iterate 6 refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_newCreate _) fun _ => ?_
  refine polKeep_cleanup _ ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind (polKeep_transaction _ ?_) fun _ =>
    polKeep_bind (polKeep_newAnchor _ _) fun _ => polKeep_of_still (still_pure _)
  refine polKeep_bind (polKeep_newTables _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (polKeep_each _ (fun _ _ => polKeep_bind (ins _) fun _ =>
    polKeep_of_still (still_pure _)) _ _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still still_token) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (ins _) fun _ => ?_
  refine polKeep_bind (polKeep_ite _ (polKeep_bind (ins _) fun _ => polKeep_of_still (still_pure _))
    (polKeep_of_still (still_pure _))) fun _ => polKeep_of_still (still_pure _)

theorem polKeep_newStore (a b : Ref) (seed : Bytes) (label : Nat) (opening : Option Opening) :
    PolKeep (Endpoint.newStore a b seed label opening) := by
  unfold Endpoint.newStore
  refine polKeep_bind (polKeep_of_still (still_ask _ _)) fun _ => ?_
  refine polKeep_bind (polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ =>
    polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ =>
      polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ =>
        polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => polKeep_provision _ _ _ _ _ _ _ _ _ _)
    fun _ => polKeep_of_still (still_pure _)

macro_rules
  | `(tactic| guard_keep) => `(tactic| first
    | with_reducible exact polKeep_of_still still_mayRefuse
    | ((with_reducible refine polKeep_durable _ ?_); intro w; rfl))

theorem polKeep_moveStaged (p : Ref) : PolKeep (moveStaged p) := by
  unfold moveStaged
  dsimp only
  guard_keep

theorem polKeep_endpointFinish (s : Ref) (h : Handover) : PolKeep (Endpoint.finish s h) := by
  unfold Endpoint.finish peek
  refine polKeep_bind (polKeep_moveStaged _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still (still_pure _)) ?_
  refine polKeep_bind (polKeep_of_still (still_find _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  guard_keep

theorem polKeep_takeChunk (s : Ref) (k : Nat) (p : Purpose) : PolKeep (Endpoint.takeChunk s k p) := by
  unfold Endpoint.takeChunk Sql.chunk Sql.dropChunk
  guard_keep

theorem polKeep_remember (s : Ref) (role : Bool) (label : Nat) (document : Bytes) (b : Ref) :
    PolKeep (Endpoint.remember s role label document b) := by
  unfold Endpoint.remember Sql.addRecord Sql.setIntent
  guard_keep

theorem polKeep_paths (s b : Ref) : PolKeep (Endpoint.paths s b) := by
  unfold Endpoint.paths mayRefuse Sql.setIntent
  guard_keep

macro_rules
  | `(tactic| guard_keep) => `(tactic| first
    | with_reducible exact polKeep_newStore _ _ _ _ _
    | with_reducible exact polKeep_takeChunk _ _ _ | with_reducible exact polKeep_remember _ _ _ _ _
    | with_reducible exact polKeep_paths _ _ | with_reducible exact polKeep_endpointFinish _ _
    | with_reducible exact polKeep_sweep _ | with_reducible exact polKeep_of_still still_mayRefuse
    | (with_reducible refine polKeep_cleanup _ ?_; guard_keep))

theorem polKeep_handOver (C : Crypto) (s b : Ref) : PolKeep (Endpoint.handOver C s b) := by
  unfold Endpoint.handOver
  refine polKeep_bind ?_ fun record => ?_
  · guard_keep
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  cases record with
  | some record =>
    unfold Endpoint.samePlace
    dsimp only
    guard_keep
  | none =>
    dsimp only
    refine polKeep_bind (polKeep_of_still still_mayRefuse) fun _ => ?_
    refine polKeep_bind (polKeep_of_still (still_live _)) fun _ => ?_
    refine polKeep_bind ?_ fun count => ?_
    · guard_keep
    refine polKeep_bind ?_ fun rows => ?_
    · guard_keep
    refine polKeep_ite _ (polKeep_of_still (still_pure _)) ?_
    refine polKeep_bind (polKeep_paths _ _) fun b' => ?_
    refine polKeep_bind (polKeep_cleanup _ (polKeep_step _ ?_)) fun t => ?_
    · refine polKeep_bind (polKeep_of_still (still_ask _ _)) fun rows => ?_
      refine polKeep_ite _ ?_ ?_
      · unfold Sql.setIntent; guard_keep
      refine polKeep_ite _ (polKeep_of_still still_raise) ?_
      refine polKeep_bind (polKeep_of_still (still_need _)) fun x => ?_
      obtain ⟨carrier, key⟩ := x
      dsimp only
      refine polKeep_ite _ (polKeep_of_still still_raise) ?_
      refine polKeep_bind ?_ fun label => ?_
      · unfold Endpoint.successor nextLabel; guard_keep
      refine polKeep_bind ?_ fun ticket => ?_
      · guard_keep
      refine polKeep_bind (polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ =>
        polKeep_newStore _ _ _ _ _) fun _ => ?_
      refine polKeep_bind (polKeep_each _ (fun _ _ => polKeep_bind (polKeep_takeChunk _ _ _) fun _ =>
        polKeep_of_still (still_pure _)) _ _) fun _ => ?_
      exact polKeep_bind (polKeep_remember _ _ _ _ _) fun _ => polKeep_of_still (still_pure _)
    · rcases t with v | _
      · exact polKeep_of_still (still_pure _)
      · refine polKeep_bind (polKeep_setAttr _ _) fun _ => ?_
        refine polKeep_bind ?_ fun _ => ?_
        · guard_keep
        refine polKeep_bind (polKeep_of_still (still_need _)) fun _ => ?_
        exact polKeep_bind (polKeep_endpointFinish _ _) fun _ => polKeep_of_still (still_pure _)

theorem polKeep_side (s : Ref) (r : Role) : PolKeep (Core.side s r) :=
  polKeep_of_still (still_side _ _)

theorem polKeep_settled (s : Ref) : PolKeep (Core.settled s) := by
  unfold Core.settled
  guard_keep

theorem polKeep_offerRotation (C : Crypto) (s b : Ref) : PolKeep (Core.offerRotation C s b) := by
  unfold Core.offerRotation
  refine polKeep_bind (polKeep_side _ _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind (polKeep_of_still (still_rotationAllowed _)) fun _ => ?_
  exact polKeep_bind (polKeep_settled _) fun _ => polKeep_handOver _ _ _

/-- A successful run of the undecorated `offer` ends in a world whose policy row agrees with the
controller memory and the serial of the request: `_authorize` leaves it so, and `offer_rotation`,
with the new store that `hand_over` writes, keeps the row, the pair and the epoch. -/
theorem okInto_offerBody {P : World → Prop} (C : Crypto) (req : Loose Request) :
    OkInto P (PolicyAgrees (serialOf req)) (offerBody C req) := by
  unfold offerBody
  refine okInto_authorize_agrees req fun _ => ?_
  refine polKeep_bind (polKeep_bind (polKeep_of_still (still_self _)) fun _ =>
    polKeep_bind (polKeep_of_still (still_self _)) fun _ => polKeep_offerRotation _ _ _) fun _ => ?_
  guard_keep

/-! ### `release` up to its `_publish` -/

/-- `Controller._fail` never returns: it raises after `revoke`. -/
theorem polKeep_fail {α : Type} : PolKeep (Controller.fail : M α) := by
  intro e w a e' w' hr
  unfold Controller.fail at hr
  rw [bind_run] at hr
  rcases h : Controller.revoke e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r <;> simp [raise_run] at hr

theorem polKeep_localBatch (ep : Ref) (names : List Nat) : PolKeep (localBatch ep names) := by
  unfold localBatch Endpoint.released
  guard_keep

theorem polKeep_issueLocal (s : Ref) (blocks : Nat) : PolKeep (Core.issueLocal s blocks) := by
  unfold Core.issueLocal
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind (polKeep_of_still (still_stream _ _)) fun ep => ?_
  refine polKeep_bind (polKeep_settled _) fun _ => polKeep_step _ ?_
  refine polKeep_bind (polKeep_of_still (still_ask _ _)) fun _ => ?_
  exact polKeep_ite _ (polKeep_of_still still_raise) (polKeep_localBatch _ _)

theorem polKeep_fetchLocal (s : Ref) (b : Batch) : PolKeep (Core.fetchLocal s b) := by
  unfold Core.fetchLocal Sql.missing
  refine polKeep_bind (polKeep_of_still (still_stream _ _)) fun ep => ?_
  refine polKeep_bind (polKeep_active _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_ite _ (polKeep_of_still still_raise) (polKeep_step _ ?_)
  refine polKeep_bind (polKeep_of_still (still_ask _ _)) fun _ => ?_
  exact polKeep_ite _ (polKeep_of_still (still_pure _)) (polKeep_bind (polKeep_localBatch _ _) fun _ =>
    polKeep_of_still (still_pure _))

theorem polKeep_select (names : Loose (List (Loose Int))) : PolKeep (Controller.select names) := by
  unfold Controller.select
  refine polKeep_bind (polKeep_of_still (still_blockNames _)) fun _ => ?_
  guard_keep

theorem polKeep_matches (b : Option Batch) (names : List Nat) :
    PolKeep (Controller.matches b names) := by
  unfold Controller.matches
  cases b with
  | none => exact polKeep_of_still (still_pure _)
  | some b => dsimp only; guard_keep

/-- The translation's `release` up to its `_publish`: the batch issued and the names selected. -/
def releaseBody (req : Loose Request) (names : Loose (List (Loose Int))) : M (Batch × List Nat) := do
  let _ ← Controller.authorize req
  let names ← Controller.select names
  let t5 ← self? Control.a
  let issued ← Core.issueLocal t5 names.length
  let t7 ← Controller.matches (some issued) names
  let () ← (if (!t7) then do
      let _ ← (Controller.fail : M Unit)
      pure ()
    else do
      pure ())
  let t9 ← self? Control.b
  let fetched ← Core.fetchLocal t9 issued
  let t11 ← Controller.matches fetched names
  let () ← (if (!t11) then do
      let _ ← (Controller.fail : M Unit)
      pure ()
    else do
      pure ())
  let t13 ← (do let f ← need fetched; let k ← Controller.agree issued f; pure (decide (k = 0)))
  let () ← (if t13 then do
      let _ ← (Controller.fail : M Unit)
      pure ()
    else do
      pure ())
  pure (issued,names)

/-- `release` is `releaseBody`, then `_publish` with the serial and the selected names, then the
batch. -/
theorem release_split (req : Loose Request) (names : Loose (List (Loose Int))) :
    Controller.release req names = (releaseBody req names >>= fun q =>
      Controller.publish (serialOf req) q.2 >>= fun _ => pure q.1) := by
  simp only [Controller.release,releaseBody,bind_assoc,pure_bind]

/-- A successful run of `releaseBody` ends in a world whose policy row agrees with the controller
memory and the serial of the request: `_authorize` leaves it so, `_select`, `issue_local`,
`fetch_local` and the tests keep the row, the pair and the epoch, and `_fail` never returns. -/
theorem okInto_releaseBody {P : World → Prop} (req : Loose Request)
    (names : Loose (List (Loose Int))) :
    OkInto P (PolicyAgrees (serialOf req)) (releaseBody req names) := by
  unfold releaseBody
  refine okInto_authorize_agrees req fun _ => ?_
  have fl : ∀ c : Bool, PolKeep (if c then do let _ ← (Controller.fail : M Unit); pure () else pure ()) :=
    fun c => polKeep_ite _ (polKeep_bind polKeep_fail fun _ => polKeep_of_still (still_pure _))
      (polKeep_of_still (still_pure _))
  refine polKeep_bind (polKeep_select _) fun ns => ?_
  refine polKeep_bind (polKeep_of_still (still_self _)) fun _ => ?_
  refine polKeep_bind (polKeep_issueLocal _ _) fun _ => ?_
  refine polKeep_bind (polKeep_matches _ _) fun _ => ?_
  refine polKeep_bind (fl _) fun _ => ?_
  refine polKeep_bind (polKeep_of_still (still_self _)) fun _ => ?_
  refine polKeep_bind (polKeep_fetchLocal _ _) fun _ => ?_
  refine polKeep_bind (polKeep_matches _ _) fun _ => ?_
  refine polKeep_bind (fl _) fun _ => ?_
  refine polKeep_bind (polKeep_bind (polKeep_of_still (still_need _)) fun _ =>
    polKeep_bind (polKeep_of_still (still_pure _)) fun _ => polKeep_of_still (still_pure _)) fun _ => ?_
  exact polKeep_bind (fl _) fun _ => polKeep_of_still (still_pure _)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

