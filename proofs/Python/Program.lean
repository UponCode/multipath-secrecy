import Python.Tree
import Python.Guard
import Python.LedgerCalls
import Python.SettleApply
import Python.Methods.Controller_agree
import Python.Methods.Controller_close
import Python.Methods.Controller_commit
import Python.Methods.Controller_fail
import Python.Methods.Controller_finish
import Python.Methods.Controller_history
import Python.Methods.Controller_matches
import Python.Methods.Controller_offer
import Python.Methods.Controller_open
import Python.Methods.Controller_publish
import Python.Methods.Controller_receive
import Python.Methods.Controller_recoverPrefix
import Python.Methods.Controller_revoke
import Python.Methods.Controller_select
import Python.Methods.Controller_settle
import Python.Methods.Controller_stage
import Python.Methods.Core_active
import Python.Methods.Core_fence
import Python.Methods.Core_fetchLocal
import Python.Methods.Core_finish
import Python.Methods.Core_issueLocal
import Python.Methods.Core_open
import Python.Methods.Core_prepareRotation
import Python.Methods.Core_receive
import Python.Methods.Core_resume
import Python.Methods.Core_rotationAllowed
import Python.Methods.Core_settle
import Python.Methods.Core_settled
import Python.Methods.Core_stream
import Python.Methods.Endpoint_confirm
import Python.Methods.Endpoint_finish
import Python.Methods.Endpoint_grant
import Python.Methods.Endpoint_handOver
import Python.Methods.Endpoint_newStore
import Python.Methods.Endpoint_takeOver
import Python.Methods.Endpoint_open
import Python.Methods.Endpoint_openWithReceipt
import Python.Methods.Endpoint_paths
import Python.Methods.Endpoint_receiveRound
import Python.Methods.Endpoint_released
import Python.Methods.Endpoint_remember
import Python.Methods.Endpoint_samePlace
import Python.Methods.Endpoint_sessionLimits
import Python.Methods.Endpoint_streamAnswer
import Python.Methods.Endpoint_streamReceive
import Python.Methods.Endpoint_successor
import Python.Methods.Endpoint_sweep
import Python.Methods.Endpoint_takeChunk
import Python.Methods.create
import Python.Methods.localBatch
import Python.Methods.marksOf
import Python.Methods.parseFrame
import Python.Methods.provisionPair
import Python.Methods.reserve
set_option autoImplicit false

/-!
# All dumped functions as one Python program

`Program.prog C n` is the method table of the 81 translated functions, all of them dumped into `Python.Ast`,
in which every call runs the body of the callee as Python, at most `n` calls deep, and the value
it returns flows on. A method decorated with `_guard` is the wrapper `guarded` of the decorator,
run as Python (`guardAst` of `Python.Guard`), around its dumped body, which the table holds under
`<method>.__wrapped__`. `startProg` of `Python.Tree` is the table of the 21 functions of `Controller.start`,
with the decorator as the frozen leaf `Controller.guard`. The lemmas `prog_<fn>` give each function
on this table from its own theorem, with the specifications of its callees discharged by the
lemmas of the levels below; a lemma of level `k` holds for every depth `n + k`.

Whole call trees of entry points of the controller. `EqOn P p q`: the same outcome, environment
and world from every environment and from every world that satisfies `P`.

* `controller_start_composed`, `controller_receive_composed`, `controller_finish_composed`,
  `controller_recoverPrefix_composed`: on the worlds where the start counter of the controller's
  first handle is within its cap (`StartsWithinCap w.ctl.a w`), the condition under which
  `_authorize` agrees; `_authorize` keeps it for the calls of `status()` that follow on that
  handle. The decorator `_guard` runs as Python: after the body, the wrapper calls the dumped
  `_publish`, which agrees with the translation's on the worlds where the policy row agrees with
  the controller memory and the request's serial (`PolicyAgrees`). `_authorize` leaves the row so
  (`authorize_agrees`), and the rest of each body keeps the row, the pair and the epoch of the
  controller memory (`okInto_startBody` and the others of `Python.Guard`), so no condition is
  added. The wrapper is one call more than the body: `start` and `recover_prefix` hold with calls
  at least `n+6` deep, `receive` and `finish` at least `n+7`.
* `controller_settle_composed`: the same condition, for any `retire_pair` and a Python value
  `position` that decodes to the position (`hpos`). Both branches run as Python: the retirement
  branch calls `Controller.revoke` and returns the string `'retired'` (`settleVal`). `Core.fence`
  keeps the condition for `Core.settle` (`sigSKeep_fence`), and `_authorize` leaves the policy
  row agreeing with the request's serial (`authorize_agrees`), the condition of `_publish`.
* `controller_revoke_composed` (`Controller.revoke`) and `controller_fail_composed`
  (`Controller._fail`): from every environment and world. `revoke` has two
  `except Exception as exc` handlers that record the exception and do not re-raise; they are the
  catching `try` of the semantics (`Stmt.tryExcept`), which catches every exception of the
  model, as the translation's `attempt` does.
* `controller_open_composed` (`Controller.__init__`) and `provisionPair_composed`: from every
  world; the latter for a registry path other than `None` and `1 ≤ label + sessions`.
  `__init__` reaches `_publish` with the policy row it read (`PolicyAgrees`). `create` calls `provision`,
  run as Python.
* `controller_select_composed` (`_select`, a helper of `release`): on the worlds where
  the start counter of the controller's second handle is within its cap if that handle is
  Alice's. `prog_close` is `Controller.close`, which calls no dumped function.
* `Python.CommandTrees` composes the other three commands, `Controller.rotate`, `offer` and
  `release`, from every world.

Every call of a translated function in these trees runs as Python, the decorator `_guard` included:
its wrapper (`guardAst`) and, after the bodies, the dumped `_publish` with its calls of `_marks`,
`_floor`, `_stage`, `_commit` and `witness`. The text of `_guard` is not dumped;
`scripts/python_dump.py` compares it with a stored hash (`guard_source`), which only detects a
change of that text: that `guardAst` renders it, like the hand-written test `if path is None` of
`witnessPathAst`, is checked by reading. What keeps the translation's meaning is the leaves of the
dump, whose meanings are the Lean texts of the entries of `scripts/host_table.py` (SQL statements,
file operations, attributes, refusals, facts of the profile and representations of values; one of them, `Endpoint.reload`, calls the
translation's `fromRaw`). `status()[key]` is the call of `status()` followed by the read
of one component of the tuple that represents the dict (`statusKey`); its specifications are
`Core_status_sem` (Alice, start counter within its cap) and `Core_status_bob` (Bob).

`Core.activate`, `Core.offerRotation` and `Core.takeRotation` are composed in
`Python.CommandTrees`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]
namespace Program

/-- How a call binds its arguments, then the body of the callee, for every dumped function.

* The parameters are those of the docstring of the dump, positional first, then the keyword-only
  ones: the dump passes keyword arguments after the positional ones, in parameter order, and
  fills in the constant defaults at the call site.
* The class method `Material.from_raw` gets its class, and `random_bytes` of `Endpoint.start`,
  when left out, gets its default `secrets.token_bytes`. Neither value is representable here:
  both are the placeholder `.obj .other` (the class is never read, and the call of
  `random_bytes` is the leaf `coin`). The static methods `_agree` and `_same_place` get no
  receiver.
* A method decorated with `@_guard` (`start`, `receive`, `finish`, `recover_prefix`, `offer` of
  `Controller`) is the wrapper `guarded` of `_guard`, run as Python (`guardAst`): it calls the
  undecorated method, which the table holds under `<method>.__wrapped__` (the attribute that
  `functools.wraps` sets), then the dumped `_publish`.
* A constructor `Core(...)` or `_Store(...)` is the call of `__init__` on the handle of the new
  object (`Python.Ast` notes), so its entry is `Core.open` or `Endpoint.open`.
* `site_ledger.witness` begins with Python's own test `if path is None: return`
  (`witnessPathAst`) in place of the table leaf of the dump.
* `core.RoundFrames(b"", routes)`, which `Core.receive` calls by name, is its routes: the
  representation of the leaf table (`RoundFrames(b"", _r)` is `r`), which `Endpoint.receive_round`
  reads. Any other call of it is outside the model (`bad`).
* `self._again(...)` in `Endpoint.hand_over` calls a method that is not translated. It has no entry
  here, so with `again=True`, which no translated caller passes, the call is outside the model. -/
def progTree (C : Crypto) (m : Methods) (g : Gens) (f : String) (vs : List Val) : M Val :=
  if f = "wireId" then run m g ["name"] (wireIdAst C) vs
  else if f = "parseFrame" then run m g ["frame", "payload_size"] (parseFrameAst C) vs
  else if f = "children" then run m g ["name"] (childrenAst C) vs
  else if f = "fromRaw" then run m g ["cls", "raw", "block", "tag"] (fromRawAst C)
    (.obj .other :: vs)
  else if f = "Endpoint.anchored" then run m g ["self"] (Endpoint_anchoredAst C) vs
  else if f = "Endpoint.writeAnchor" then run m g ["self"] (Endpoint_writeAnchorAst C) vs
  else if f = "Endpoint.kept" then run m g ["self"] (Endpoint_keptAst C) vs
  else if f = "Endpoint.live" then run m g ["self"] (Endpoint_liveAst C) vs
  else if f = "Endpoint.takeMask" then run m g ["self", "name"] (Endpoint_takeMaskAst C) vs
  else if f = "Endpoint.takeChunk" then run m g ["self", "name", "purpose"]
    (Endpoint_takeChunkAst C) vs
  else if f = "Endpoint.grant" then run m g ["self", "name", "material"] (Endpoint_grantAst C) vs
  else if f = "Endpoint.spendStart" then run m g ["self"] (Endpoint_spendStartAst C) vs
  else if f = "Endpoint.released" then run m g ["self", "count"] (Endpoint_releasedAst C) vs
  else if f = "Endpoint.nextParent" then run m g ["self"] (Endpoint_nextParentAst C) vs
  else if f = "Endpoint.start" then run m g ["self", "name", "random_bytes"] (Endpoint_startAst C)
    (if vs.length = 2 then vs ++ [.obj .other] else vs)
  else if f = "Endpoint.streamReceive" then run m g ["self", "name", "routes", "claimed_tag"]
    (Endpoint_streamReceiveAst C) vs
  else if f = "Endpoint.receiveRound" then run m g ["self", "frames"] (Endpoint_receiveRoundAst C)
    vs
  else if f = "Endpoint.streamAnswer" then run m g ["self", "name", "echo"]
    (Endpoint_streamAnswerAst C) vs
  else if f = "Endpoint.confirm" then run m g ["self", "frame"] (Endpoint_confirmAst C) vs
  else if f = "Core.side" then run m g ["self", "role"] (Core_sideAst C) vs
  else if f = "Core.transition" then run m g ["self"] (Core_transitionAst C) vs
  else if f = "Core.rotationAllowed" then run m g ["self"] (Core_rotationAllowedAst C) vs
  else if f = "Core.stream" then run m g ["self", "role"] (Core_streamAst C) vs
  else if f = "Core.status" then run m g ["self"] (Core_statusAst C) vs
  else if f = "Core.active" then run m g ["self"] (Core_activeAst C) vs
  else if f = "Core.settled" then run m g ["self"] (Core_settledAst C) vs
  else if f = "Core.fence" then run m g ["self", "attempt"] (Core_fenceAst C) vs
  else if f = "Core.settle" then run m g ["self", "fence"] (Core_settleAst C) vs
  else if f = "localBatch" then run m g ["ep", "names"] (localBatchAst C) vs
  else if f = "Core.issueLocal" then run m g ["self", "blocks"] (Core_issueLocalAst C) vs
  else if f = "Core.fetchLocal" then run m g ["self", "request"] (Core_fetchLocalAst C) vs
  else if f = "Core.prepareRotation" then run m g ["self"] (Core_prepareRotationAst C) vs
  else if f = "Core.resume" then run m g ["self", "session", "generation"] (Core_resumeAst C) vs
  else if f = "Core.start" then run m g ["self"] (Core_startAst C) vs
  else if f = "Core.receive" then run m g ["self", "routes"] (Core_receiveAst C) vs
  else if f = "Core.finish" then run m g ["self", "ack"] (Core_finishAst C) vs
  else if f = "witness" then run m g
    ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim", "expected",
      "successor", "names", "label"]
    (witnessPathAst C) vs
  else if f = "identities" then run m g ["a", "b", "label", "depth"] (identitiesAst C) vs
  else if f = "marksOf" then run m g ["a", "b"] (marksOfAst C) vs
  else if f = "Controller.close" then run m g ["self"] (Controller_closeAst C) vs
  else if f = "Controller.floor" then run m g ["self"] (Controller_floorAst C) vs
  else if f = "Controller.history" then run m g ["self"] (Controller_historyAst C) vs
  else if f = "Controller.stage" then run m g ["self"] (Controller_stageAst C) vs
  else if f = "Controller.commit" then run m g
    ["self", "epoch", "serial", "marks", "pending", "names"] (Controller_commitAst C) vs
  else if f = "Controller.publish" then run m g ["self", "serial", "names"]
    (Controller_publishAst C) vs
  else if f = "Controller.revoke" then run m g ["self"] (Controller_revokeAst C) vs
  else if f = "Controller.fail" then run m g ["self", "reason"] (Controller_failAst C) vs
  else if f = "Controller.authorize" then run m g ["self", "req"] (Controller_authorizeAst C) vs
  else if f = "Controller.start" then run m g ["self", "req"]
    (guardAst "Controller.start.__wrapped__" ["self", "req"]) vs
  else if f = "Controller.start.__wrapped__" then run m g ["self", "req"] (Controller_startAst C) vs
  else if f = "Controller.receive" then run m g ["self", "req", "frames"]
    (guardAst "Controller.receive.__wrapped__" ["self", "req", "frames"]) vs
  else if f = "Controller.receive.__wrapped__" then run m g ["self", "req", "frames"]
    (Controller_receiveAst C) vs
  else if f = "Controller.finish" then run m g ["self", "req", "ack"]
    (guardAst "Controller.finish.__wrapped__" ["self", "req", "ack"]) vs
  else if f = "Controller.finish.__wrapped__" then run m g ["self", "req", "ack"]
    (Controller_finishAst C) vs
  else if f = "Controller.settle" then run m g ["self", "req", "position", "retire_pair"]
    (Controller_settleAst C) vs
  else if f = "Controller.recoverPrefix" then run m g ["self", "req"]
    (guardAst "Controller.recoverPrefix.__wrapped__" ["self", "req"]) vs
  else if f = "Controller.recoverPrefix.__wrapped__" then run m g ["self", "req"]
    (Controller_recoverPrefixAst C) vs
  else if f = "Controller.select" then run m g ["self", "names"] (Controller_selectAst C) vs
  else if f = "Controller.agree" then run m g ["issued", "fetched"] (Controller_agreeAst C) vs
  else if f = "reserve" then run m g ["path", "pair", "label", "count"] (reserveAst C) vs
  else if f = "create" then run m g
    ["store", "anchor", "role", "seed", "session", "limit", "rotation_starts", "session_cap",
      "stream", "managed"]
    (createAst C) vs
  else if f = "Endpoint.remember" then run m g
    ["self", "role", "label", "identifiers", "document", "digest", "new_store", "new_anchor"]
    (Endpoint_rememberAst C) vs
  else if f = "Endpoint.sweep" then run m g ["self"] (Endpoint_sweepAst C) vs
  else if f = "Endpoint.sessionLimits" then run m g ["self"] (Endpoint_sessionLimitsAst C) vs
  else if f = "Endpoint.open" then run m g ["self", "path", "anchor", "minimum"]
    (Endpoint_openAst C) vs
  else if f = "Core.open" then run m g ["self", "store", "anchor", "minimum"] (Core_openAst C) vs
  else if f = "Controller.open" then run m g ["self", "root", "pair", "registry"]
    (Controller_openAst C) vs
  else if f = "provisionPair" then run m g
    ["root", "client", "purpose", "label", "limit", "starts", "sessions", "registry"]
    (provisionPairAst C) vs
  else if f = "Endpoint.paths" then run m g ["self", "new_store", "new_anchor"]
    (Endpoint_pathsAst C) vs
  else if f = "Endpoint.finish" then run m g ["self", "record"] (Endpoint_finishAst C) vs
  else if f = "Endpoint.successor" then run m g ["self", "identifiers"] (Endpoint_successorAst C) vs
  else if f = "Endpoint.samePlace" then run m g ["record", "new_store", "new_anchor"]
    (Endpoint_samePlaceAst C) vs
  else if f = "Endpoint.openWithReceipt" then run m g ["self", "tag", "old_session"]
    (Endpoint_openWithReceiptAst C) vs
  else if f = "Core.offerRotation" then run m g ["self", "store", "anchor", "again"]
    (Core_offerRotationAst C) vs
  else if f = "Core.takeRotation" then run m g ["self", "ticket", "store", "anchor"]
    (Core_takeRotationAst C) vs
  else if f = "Core.activate" then run m g ["self", "receipt", "previous_session"]
    (Core_activateAst C) vs
  else if f = "Controller.offer" then run m g ["self", "req"]
    (guardAst "Controller.offer.__wrapped__" ["self", "req"]) vs
  else if f = "Controller.offer.__wrapped__" then run m g ["self", "req"] (Controller_offerAst C) vs
  else if f = "Controller.rotate" then run m g ["self", "req", "ticket"] (Controller_rotateAst C) vs
  else if f = "Controller.release" then run m g ["self", "req", "names"] (Controller_releaseAst C)
    vs
  else if f = "Controller.matches" then run m g ["self", "batch", "names"] (Controller_matchesAst C)
    vs
  else if f = "provision" then run m g
    ["path", "role", "seed", "direction", "profile", "session", "max_checks", "max_answers",
      "anchor", "strict", "status", "opening", "depth", "whole_batches", "rotation_starts",
      "session_cap", "stream", "managed"]
    (provisionAst C) vs
  else if f = "Endpoint.newStore" then run m g
    ["self", "new_store", "new_anchor", "seed", "label", "opening"] (Endpoint_newStoreAst C) vs
  else if f = "Endpoint.handOver" then run m g ["self", "new_store", "new_anchor", "again"]
    (Endpoint_handOverAst C) vs
  else if f = "Endpoint.takeOver" then run m g ["self", "ticket", "new_store", "new_anchor"]
    (Endpoint_takeOverAst C) vs
  else if f = "core.RoundFrames" then
    match vs with
    | [.bytes [], r] => pure r
    | _ => bad
  else bad

/-- The generator context managers of the program: `Endpoint._step`. -/
def progGens (C : Crypto) (m : Methods) (g : Gens) (f : String) (vs : List Val) (act : M Out) :
    M Out :=
  if f = "oem_pilot.Endpoint._step" then genRun m g ["self"] (Endpoint_stepAst C) vs act
  else bad

/-- The program with calls at most `n` deep; a deeper call is outside the model (`bad`). -/
def prog (C : Crypto) : Nat → Methods × Gens
  | 0 => (fun _ _ => bad, fun _ _ _ => bad)
  | n+1 => (progTree C (prog C n).1 (prog C n).2, progGens C (prog C n).1 (prog C n).2)

/-- Pick the entry of a function in the table. -/
syntax "table" : tactic
macro_rules
  | `(tactic| table) => `(tactic| simp only [progTree,↓reduceIte,String.reduceEq])

section
variable (C : Crypto)

theorem prog_fst (k : Nat) : (prog C (k+1)).1 = progTree C (prog C k).1 (prog C k).2 := rfl
theorem prog_snd (k : Nat) : (prog C (k+1)).2 = progGens C (prog C k).1 (prog C k).2 := rfl

theorem progGens_step (m : Methods) (g : Gens) (vs : List Val) (act : M Out) :
    progGens C m g "oem_pilot.Endpoint._step" vs act =
      genRun m g ["self"] (Endpoint_stepAst C) vs act := by
  simp only [progGens,↓reduceIte]

/-! The entries of the table: one lemma per function, so that a proof picks its entry without
unfolding the program below it. -/

set_option maxRecDepth 8192

theorem progTree_wireId (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "wireId" vs = run m g ["name"] (wireIdAst C) vs := by
  table

theorem progTree_parseFrame (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "parseFrame" vs = run m g ["frame", "payload_size"] (parseFrameAst C) vs := by
  table

theorem progTree_children (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "children" vs = run m g ["name"] (childrenAst C) vs := by
  table

theorem progTree_fromRaw (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "fromRaw" vs = run m g ["cls", "raw", "block", "tag"] (fromRawAst C)
      (.obj .other :: vs) := by
  table

theorem progTree_anchored (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.anchored" vs = run m g ["self"] (Endpoint_anchoredAst C) vs := by
  table

theorem progTree_writeAnchor (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.writeAnchor" vs = run m g ["self"] (Endpoint_writeAnchorAst C) vs := by
  table

theorem progTree_kept (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.kept" vs = run m g ["self"] (Endpoint_keptAst C) vs := by
  table

theorem progTree_live (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.live" vs = run m g ["self"] (Endpoint_liveAst C) vs := by
  table

theorem progTree_takeMask (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.takeMask" vs = run m g ["self", "name"] (Endpoint_takeMaskAst C) vs :=
      by
  table

theorem progTree_takeChunk (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.takeChunk" vs = run m g ["self", "name", "purpose"]
      (Endpoint_takeChunkAst C) vs := by
  table

theorem progTree_grant (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.grant" vs = run m g ["self", "name", "material"] (Endpoint_grantAst C)
      vs := by
  table

theorem progTree_spendStart (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.spendStart" vs = run m g ["self"] (Endpoint_spendStartAst C) vs := by
  table

theorem progTree_released (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.released" vs = run m g ["self", "count"] (Endpoint_releasedAst C) vs :=
      by
  table

theorem progTree_nextParent (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.nextParent" vs = run m g ["self"] (Endpoint_nextParentAst C) vs := by
  table

theorem progTree_endpointStart (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.start" vs = run m g ["self", "name", "random_bytes"]
      (Endpoint_startAst C) (if vs.length = 2 then vs ++ [.obj .other] else vs) := by
  table

theorem progTree_streamReceive (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.streamReceive" vs = run m g ["self", "name", "routes", "claimed_tag"]
      (Endpoint_streamReceiveAst C) vs := by
  table

theorem progTree_receiveRound (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.receiveRound" vs = run m g ["self", "frames"]
      (Endpoint_receiveRoundAst C) vs := by
  table

theorem progTree_streamAnswer (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.streamAnswer" vs = run m g ["self", "name", "echo"]
      (Endpoint_streamAnswerAst C) vs := by
  table

theorem progTree_confirm (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.confirm" vs = run m g ["self", "frame"] (Endpoint_confirmAst C) vs :=
      by
  table

theorem progTree_side (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.side" vs = run m g ["self", "role"] (Core_sideAst C) vs := by
  table

theorem progTree_transition (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.transition" vs = run m g ["self"] (Core_transitionAst C) vs := by
  table

theorem progTree_rotationAllowed (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.rotationAllowed" vs = run m g ["self"] (Core_rotationAllowedAst C) vs := by
  table

theorem progTree_stream (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.stream" vs = run m g ["self", "role"] (Core_streamAst C) vs := by
  table

theorem progTree_status (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.status" vs = run m g ["self"] (Core_statusAst C) vs := by
  table

theorem progTree_active (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.active" vs = run m g ["self"] (Core_activeAst C) vs := by
  table

theorem progTree_settled (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.settled" vs = run m g ["self"] (Core_settledAst C) vs := by
  table

theorem progTree_fence (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.fence" vs = run m g ["self", "attempt"] (Core_fenceAst C) vs := by
  table

theorem progTree_coreSettle (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.settle" vs = run m g ["self", "fence"] (Core_settleAst C) vs := by
  table

theorem progTree_localBatch (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "localBatch" vs = run m g ["ep", "names"] (localBatchAst C) vs := by
  table

theorem progTree_issueLocal (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.issueLocal" vs = run m g ["self", "blocks"] (Core_issueLocalAst C) vs := by
  table

theorem progTree_fetchLocal (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.fetchLocal" vs = run m g ["self", "request"] (Core_fetchLocalAst C) vs :=
      by
  table

theorem progTree_prepareRotation (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.prepareRotation" vs = run m g ["self"] (Core_prepareRotationAst C) vs := by
  table

theorem progTree_resume (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.resume" vs = run m g ["self", "session", "generation"] (Core_resumeAst C)
      vs := by
  table

theorem progTree_coreStart (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.start" vs = run m g ["self"] (Core_startAst C) vs := by
  table

theorem progTree_coreReceive (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.receive" vs = run m g ["self", "routes"] (Core_receiveAst C) vs := by
  table

theorem progTree_coreFinish (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.finish" vs = run m g ["self", "ack"] (Core_finishAst C) vs := by
  table

theorem progTree_witness (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "witness" vs = run m g
      ["path", "pair", "epoch", "serial", "marks", "publish", "revoke", "owner", "claim",
        "expected", "successor", "names", "label"]
      (witnessPathAst C) vs := by
  table

theorem progTree_identities (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "identities" vs = run m g ["a", "b", "label", "depth"] (identitiesAst C) vs := by
  table

theorem progTree_marksOf (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "marksOf" vs = run m g ["a", "b"] (marksOfAst C) vs := by
  table

theorem progTree_close (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.close" vs = run m g ["self"] (Controller_closeAst C) vs := by
  table

theorem progTree_floor (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.floor" vs = run m g ["self"] (Controller_floorAst C) vs := by
  table

theorem progTree_history (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.history" vs = run m g ["self"] (Controller_historyAst C) vs := by
  table

theorem progTree_stage (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.stage" vs = run m g ["self"] (Controller_stageAst C) vs := by
  table

theorem progTree_commit (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.commit" vs = run m g
      ["self", "epoch", "serial", "marks", "pending", "names"] (Controller_commitAst C) vs := by
  table

theorem progTree_publish (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.publish" vs = run m g ["self", "serial", "names"]
      (Controller_publishAst C) vs := by
  table

theorem progTree_revoke (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.revoke" vs = run m g ["self"] (Controller_revokeAst C) vs := by
  table

theorem progTree_fail (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.fail" vs = run m g ["self", "reason"] (Controller_failAst C) vs := by
  table

theorem progTree_authorize (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.authorize" vs = run m g ["self", "req"] (Controller_authorizeAst C)
      vs := by
  table

theorem progTree_controllerStart (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.start" vs = run m g ["self", "req"]
      (guardAst "Controller.start.__wrapped__" ["self", "req"]) vs := by
  table

theorem progTree_startWrapped (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.start.__wrapped__" vs = run m g ["self", "req"]
      (Controller_startAst C) vs := by
  table

theorem progTree_controllerReceive (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.receive" vs = run m g ["self", "req", "frames"]
      (guardAst "Controller.receive.__wrapped__" ["self", "req", "frames"]) vs := by
  table

theorem progTree_receiveWrapped (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.receive.__wrapped__" vs = run m g ["self", "req", "frames"]
      (Controller_receiveAst C) vs := by
  table

theorem progTree_controllerFinish (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.finish" vs = run m g ["self", "req", "ack"]
      (guardAst "Controller.finish.__wrapped__" ["self", "req", "ack"]) vs := by
  table

theorem progTree_finishWrapped (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.finish.__wrapped__" vs = run m g ["self", "req", "ack"]
      (Controller_finishAst C) vs := by
  table

theorem progTree_controllerSettle (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.settle" vs = run m g ["self", "req", "position", "retire_pair"]
      (Controller_settleAst C) vs := by
  table

theorem progTree_recoverPrefix (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.recoverPrefix" vs = run m g ["self", "req"]
      (guardAst "Controller.recoverPrefix.__wrapped__" ["self", "req"]) vs := by
  table

theorem progTree_recoverPrefixWrapped (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.recoverPrefix.__wrapped__" vs = run m g ["self", "req"]
      (Controller_recoverPrefixAst C) vs := by
  table

theorem progTree_select (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.select" vs = run m g ["self", "names"] (Controller_selectAst C) vs :=
      by
  table

theorem progTree_agree (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.agree" vs = run m g ["issued", "fetched"] (Controller_agreeAst C) vs
      := by
  table

theorem progTree_reserve (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "reserve" vs = run m g ["path", "pair", "label", "count"] (reserveAst C) vs := by
  table

theorem progTree_create (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "create" vs = run m g
      ["store", "anchor", "role", "seed", "session", "limit", "rotation_starts", "session_cap",
        "stream", "managed"]
      (createAst C) vs := by
  table

theorem progTree_remember (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.remember" vs = run m g
      ["self", "role", "label", "identifiers", "document", "digest", "new_store", "new_anchor"]
      (Endpoint_rememberAst C) vs := by
  table

theorem progTree_sweep (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.sweep" vs = run m g ["self"] (Endpoint_sweepAst C) vs := by
  table

theorem progTree_sessionLimits (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.sessionLimits" vs = run m g ["self"] (Endpoint_sessionLimitsAst C) vs
      := by
  table

theorem progTree_endpointOpen (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.open" vs = run m g ["self", "path", "anchor", "minimum"]
      (Endpoint_openAst C) vs := by
  table

theorem progTree_coreOpen (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.open" vs = run m g ["self", "store", "anchor", "minimum"] (Core_openAst C)
      vs := by
  table

theorem progTree_controllerOpen (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.open" vs = run m g ["self", "root", "pair", "registry"]
      (Controller_openAst C) vs := by
  table

theorem progTree_provisionPair (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "provisionPair" vs = run m g
      ["root", "client", "purpose", "label", "limit", "starts", "sessions", "registry"]
      (provisionPairAst C) vs := by
  table

theorem progTree_paths (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.paths" vs = run m g ["self", "new_store", "new_anchor"]
      (Endpoint_pathsAst C) vs := by
  table

theorem progTree_endpointFinish (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.finish" vs = run m g ["self", "record"] (Endpoint_finishAst C) vs := by
  table

theorem progTree_successor (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.successor" vs = run m g ["self", "identifiers"]
      (Endpoint_successorAst C) vs := by
  table

theorem progTree_samePlace (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.samePlace" vs = run m g ["record", "new_store", "new_anchor"]
      (Endpoint_samePlaceAst C) vs := by
  table

theorem progTree_openWithReceipt (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.openWithReceipt" vs = run m g ["self", "tag", "old_session"]
      (Endpoint_openWithReceiptAst C) vs := by
  table

theorem progTree_offerRotation (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.offerRotation" vs = run m g ["self", "store", "anchor", "again"]
      (Core_offerRotationAst C) vs := by
  table

theorem progTree_takeRotation (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.takeRotation" vs = run m g ["self", "ticket", "store", "anchor"]
      (Core_takeRotationAst C) vs := by
  table

theorem progTree_activate (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Core.activate" vs = run m g ["self", "receipt", "previous_session"]
      (Core_activateAst C) vs := by
  table

theorem progTree_controllerOffer (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.offer" vs = run m g ["self", "req"]
      (guardAst "Controller.offer.__wrapped__" ["self", "req"]) vs := by
  table

theorem progTree_offerWrapped (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.offer.__wrapped__" vs = run m g ["self", "req"]
      (Controller_offerAst C) vs := by
  table

theorem progTree_rotate (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.rotate" vs = run m g ["self", "req", "ticket"]
      (Controller_rotateAst C) vs := by
  table

theorem progTree_roundFrames (m : Methods) (g : Gens) (r : Val) :
    progTree C m g "core.RoundFrames" [.bytes [], r] = pure r := by
  table

theorem progTree_release (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.release" vs = run m g ["self", "req", "names"]
      (Controller_releaseAst C) vs := by
  table

theorem progTree_matches (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Controller.matches" vs = run m g ["self", "batch", "names"]
      (Controller_matchesAst C) vs := by
  table

theorem progTree_provision (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "provision" vs = run m g
      ["path", "role", "seed", "direction", "profile", "session", "max_checks", "max_answers",
        "anchor", "strict", "status", "opening", "depth", "whole_batches", "rotation_starts",
        "session_cap", "stream", "managed"]
      (provisionAst C) vs := by
  table

theorem progTree_newStore (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.newStore" vs = run m g
      ["self", "new_store", "new_anchor", "seed", "label", "opening"] (Endpoint_newStoreAst C)
      vs := by
  table

theorem progTree_handOver (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.handOver" vs = run m g
      ["self", "new_store", "new_anchor", "again"] (Endpoint_handOverAst C) vs := by
  table

theorem progTree_takeOver (m : Methods) (g : Gens) (vs : List Val) :
    progTree C m g "Endpoint.takeOver" vs = run m g
      ["self", "ticket", "new_store", "new_anchor"] (Endpoint_takeOverAst C) vs := by
  table

end

section
variable (C : Crypto) (n : Nat)

/-! ### Level 1: functions that call no dumped function -/

theorem prog_kept (s : Ref) :
    (prog C (n+1)).1 "Endpoint.kept" [enc s] = enc <$> Endpoint.kept s := by
  rw [prog_fst,progTree_kept]
  exact Endpoint_kept_sem C _ _ s

theorem prog_spendStart (s : Ref) :
    (prog C (n+1)).1 "Endpoint.spendStart" [enc s] = enc <$> Endpoint.spendStart s := by
  rw [prog_fst,progTree_spendStart]
  exact Endpoint_spendStart_sem C _ _ s

theorem prog_takeMask (s : Ref) (k : Nat) :
    (prog C (n+1)).1 "Endpoint.takeMask" [enc s, enc k] = enc <$> Endpoint.takeMask s k := by
  rw [prog_fst,progTree_takeMask]
  exact Endpoint_takeMask_sem C _ _ s k

theorem prog_takeChunk (s : Ref) (k : Nat) (p : Purpose) :
    (prog C (n+1)).1 "Endpoint.takeChunk" [enc s, enc k, enc p] =
      enc <$> Endpoint.takeChunk s k p := by
  rw [prog_fst,progTree_takeChunk]
  exact Endpoint_takeChunk_sem C _ _ s k p

theorem prog_released (s : Ref) (k : Nat) :
    (prog C (n+1)).1 "Endpoint.released" [enc s, enc k] = enc <$> Endpoint.released s k := by
  rw [prog_fst,progTree_released]
  exact Endpoint_released_sem C _ _ s k

theorem prog_children (k : Nat) :
    (prog C (n+1)).1 "children" [enc k] = enc <$> children k := by
  rw [prog_fst,progTree_children]
  exact children_sem C _ _ k

theorem prog_fromRaw (r : Bytes) (b t : Nat) :
    (prog C (n+1)).1 "fromRaw" [enc r, enc b, enc t] = enc <$> fromRaw r b t := by
  rw [prog_fst,progTree_fromRaw]
  exact fromRaw_sem C _ _ _ r b t

theorem prog_wireId (k : Nat) :
    (prog C (n+1)).1 "wireId" [enc k] = enc <$> wireId k := by
  rw [prog_fst,progTree_wireId]
  exact wireId_sem C _ _ k

theorem prog_parseFrame (fr : Bytes) (k : Nat) :
    (prog C (n+1)).1 "parseFrame" [enc fr, enc k] = enc <$> parseFrame fr k := by
  rw [prog_fst,progTree_parseFrame]
  exact parseFrame_sem C _ _ fr k

theorem prog_anchored (s : Ref) :
    (prog C (n+1)).1 "Endpoint.anchored" [enc s] = enc <$> Endpoint.anchored s := by
  rw [prog_fst,progTree_anchored]
  exact Endpoint_anchored_sem C _ _ s

theorem prog_writeAnchor (s : Ref) :
    (prog C (n+1)).1 "Endpoint.writeAnchor" [enc s] = enc <$> Endpoint.writeAnchor s := by
  rw [prog_fst,progTree_writeAnchor]
  exact Endpoint_writeAnchor_sem C _ _ s

theorem prog_endpointFinish (s : Ref) (record : Handover) :
    (prog C (n+1)).1 "Endpoint.finish" [enc s, enc record] = enc <$> Endpoint.finish s record := by
  rw [prog_fst,progTree_endpointFinish]
  exact Endpoint_finish_sem C _ _ s record

theorem prog_remember (identifiers digest newAnchor : Val) (s : Ref) (role : Bool) (label : Nat)
    (document : Bytes) (newStore : Ref) :
    (prog C (n+1)).1 "Endpoint.remember" [enc s, .str (issuerText role), enc label, identifiers, enc document,
      digest, enc newStore, newAnchor] =
      enc <$> Endpoint.remember s role label document newStore := by
  rw [prog_fst,progTree_remember]
  exact Endpoint_remember_sem C _ _ identifiers digest newAnchor s role label document newStore

theorem prog_samePlace (newAnchor : Val) (record : Handover) (newStore : Ref) :
    (prog C (n+1)).1 "Endpoint.samePlace" [enc record, enc newStore, newAnchor] =
      enc <$> Endpoint.samePlace record newStore := by
  rw [prog_fst,progTree_samePlace]
  exact Endpoint_samePlace_sem C _ _ newAnchor record newStore

theorem prog_successor (identifiers : Val) (s : Ref) :
    (prog C (n+1)).1 "Endpoint.successor" [enc s, identifiers] = enc <$> Endpoint.successor s := by
  rw [prog_fst,progTree_successor]
  exact Endpoint_successor_sem C _ _ identifiers s

theorem prog_side (s : Ref) (ρ : Role) :
    (prog C (n+1)).1 "Core.side" [enc s, enc ρ] = enc <$> Core.side s ρ := by
  rw [prog_fst,progTree_side]
  exact Core_side_sem C _ _ s ρ

theorem prog_transition (s : Ref) :
    (prog C (n+1)).1 "Core.transition" [enc s] = enc <$> Core.transition s := by
  rw [prog_fst,progTree_transition]
  exact Core_transition_sem C _ _ s

theorem prog_identities (a b : Ref) (l d : Nat) :
    (prog C (n+1)).1 "identities" [enc a, enc b, enc l, enc d] = enc <$> identities a b l d := by
  rw [prog_fst,progTree_identities]
  exact identities_sem C _ _ a b l d

theorem prog_marksOf (a b : Ref) :
    (prog C (n+1)).1 "marksOf" [enc a, enc b] = enc <$> marksOf a b := by
  rw [prog_fst,progTree_marksOf]
  exact marksOf_sem C _ _ a b

theorem prog_floor (v : Val) :
    (prog C (n+1)).1 "Controller.floor" [v] = enc <$> Controller.floor := by
  rw [prog_fst,progTree_floor]
  exact Controller_floor_sem C _ _ v

theorem prog_close (v : Val) :
    (prog C (n+1)).1 "Controller.close" [v] = enc <$> Controller.close := by
  rw [prog_fst,progTree_close]
  exact Controller_close_sem C _ _ v

theorem prog_history (v : Val) :
    (prog C (n+1)).1 "Controller.history" [v] = enc <$> Controller.history := by
  rw [prog_fst,progTree_history]
  exact Controller_history_sem C _ _ v

theorem prog_agree (issued fetched : Batch) :
    (prog C (n+1)).1 "Controller.agree" [enc issued, enc fetched] =
      enc <$> Controller.agree issued fetched := by
  rw [prog_fst,progTree_agree]
  exact Controller_agree_sem C _ _ issued fetched

/-- `site_ledger.witness` as `_authorize` calls it (`witness_auth_path`). -/
theorem prog_witness_auth (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat) :
    (prog C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool false, .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], .none, .tuple [],
      .none] =
    enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none := by
  rw [prog_fst,progTree_witness]
  exact witness_auth_path C _ _ pair epoch serial marks owner s

/-- `site_ledger.reserve`, where `label + count` is at least 1 (`reserve_sem`). -/
theorem prog_reserve (path : Val) (pair label count : Nat) (h : 1 ≤ label + count) :
    (prog C (n+1)).1 "reserve" [path, enc pair, enc label, enc count] =
      enc <$> reserve pair label count := by
  rw [prog_fst,progTree_reserve]
  exact reserve_sem C _ _ path pair label count h

/-- `core.RoundFrames(b"", routes)` is its routes (the representation of the leaf table). -/
theorem prog_roundFrames (x : List Bytes) :
    (prog C (n+1)).1 "core.RoundFrames" [.bytes [], enc x] = pure (enc x) := by
  rw [prog_fst,progTree_roundFrames]

/-- A batch or `None` reads back to itself: a batch is never encoded as `None`. -/
instance : Round (Option Batch) := ⟨fun z => by
  cases z with
  | none => rfl
  | some z =>
    have h : (Dec.dec (enc (some z)) : Option (Option Batch)) =
        (Dec.dec (enc z) : Option Batch).map some := rfl
    rw [h,Round.round]; rfl⟩

/-- `provision` on this table, for the values of the controller's stores (`provision_sem`). -/
theorem prog_provision (direction profile anchor strict status : Val) (hanchor : anchor ≠ .none)
    (path : Slot) (role : Role) (seed : Bytes) (session checks answers : Nat)
    (opening : Option (Bytes × Bytes × Nat)) (depth starts cap : Nat) :
    (prog C (n+1)).1 "provision" [enc path, enc role, enc seed, direction, profile, enc session,
      enc checks, enc answers, anchor, strict, status, openingVal opening, enc depth, .bool true,
      enc starts, enc cap, .bool true, .bool true] =
      enc <$> provision path role seed session checks answers (openingRow opening) depth starts
        cap := by
  rw [prog_fst,progTree_provision]
  exact provision_sem C _ _ direction profile anchor strict status hanchor path role seed session
    checks answers opening depth starts cap

/-- `Controller._matches`, for any receiver: the batch, or `None`, and the names. -/
theorem prog_matches (v : Val) (b : Option Batch) (names : List Nat) :
    (prog C (n+1)).1 "Controller.matches" [v, enc b, enc names] =
      enc <$> Controller.matches b names := by
  rw [prog_fst,progTree_matches]
  exact Controller_matches_sem C _ _ v b names

/-- `site_ledger.witness` as `_commit` calls it when `_publish` passes `names=()`
(`witness_commit`). -/
theorem prog_witness_commit (pair epoch serial : Nat) (marks : Nat × Nat) (owner s pending : Nat)
    (label : Option Nat) :
    (prog C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool true, .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], enc pending,
      .tuple [],
      enc label] =
    enc <$> witness pair epoch serial marks true false owner false [s] pending [] label := by
  rw [prog_fst,progTree_witness,witness_path_other]
  exact witness_commit C _ _ _ pair epoch serial marks owner s pending label

/-- `site_ledger.witness` as `Controller.__init__` calls it on a revoked policy
(`witness_revoke`). -/
theorem prog_witness_revoke (pair epoch serial : Nat) (marks : Nat × Nat) :
    (prog C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool false, .bool true, .none, .bool false, .tuple [], .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false true 0 false [] 0 [] none := by
  rw [prog_fst,progTree_witness,witness_path_other]
  exact witness_revoke C _ _ _ pair epoch serial marks

/-- `site_ledger.witness` as `Controller.__init__` calls it to claim the pair
(`witness_claim`). -/
theorem prog_witness_claim (pair epoch serial : Nat) (marks : Nat × Nat) (owner : Nat)
    (h : List Nat) :
    (prog C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool false, .bool false, enc (OwnerId.of owner), .bool true, enc h, .none, .tuple [], .none] =
    enc <$> witness pair epoch serial marks false false owner true h 0 [] none := by
  rw [prog_fst,progTree_witness,witness_path_other]
  exact witness_claim C _ _ _ pair epoch serial marks owner h

/-- `site_ledger.witness` as `provision_pair` calls it on a registry path other than `None`:
`publish=True`, `expected=(pair,)`, `successor=initial`, and the defaults `owner=None` (the owner
0 of the translation, `None` in Python as in the ledger) and `names=()`, `label=None`. From every
world, in particular the one that `reserve` leaves, whose row has the owner `NULL`. -/
theorem prog_witness_provision (path : Val) (hp : path ≠ .none) (pair : Nat) (marks : Nat × Nat)
    (initial : Nat) :
    (prog C (n+1)).1 "witness" [path, enc pair, enc (0 : Nat), enc (0 : Nat), enc marks, .bool true,
      .bool false, .none, .bool false, .tuple [enc pair], enc initial, .tuple [], .none] =
    enc <$> witness pair 0 0 marks true false 0 false [pair] initial [] none := by
  rw [prog_fst,progTree_witness,witness_path_ne C _ _ path hp]
  have h := witness_commit C (prog C n).1 (prog C n).2 path pair 0 0 marks 0 pair initial none
  simp only [enc_owner_zero,enc_none] at h
  exact h

/-! ### Level 2 -/

/-- `create` with the values that `provision_pair` passes: an anchor path that is not `None`,
`stream=True` and `managed=True`. It calls `provision` for the final store. -/
theorem prog_create (anchor : Val) (hanchor : anchor ≠ .none) (store : Ref) (role : Role)
    (seed : Bytes) (session limit rotationStarts sessionCap : Nat) :
    (prog C (n+2)).1 "create" [enc store, anchor, enc role, enc seed, enc session, enc limit,
      enc rotationStarts, enc sessionCap, .bool true, .bool true] =
      enc <$> create store role seed session limit rotationStarts sessionCap := by
  rw [prog_fst,progTree_create]
  exact create_sem C _ _ anchor (.bool true) (.bool true) store role seed session limit
    rotationStarts sessionCap (prog_provision C n (.str "alice-to-bob") (.obj .other) anchor
      (.bool true) (.bool false) hanchor (.final store) role seed session limit limit none 0
      rotationStarts sessionCap)

/-- `Endpoint._new_store` for an anchor path that is not `None`. -/
theorem prog_newStore (anchor : Val) (hanchor : anchor ≠ .none) (a b : Ref) (seed : Bytes)
    (label : Nat) (opening : Option (Bytes × Bytes × Nat)) :
    (prog C (n+2)).1 "Endpoint.newStore" [enc a, enc b, anchor, enc seed, enc label,
      openingVal opening] = enc <$> Endpoint.newStore a b seed label (openingRow opening) := by
  rw [prog_fst,progTree_newStore]
  exact Endpoint_newStore_sem C _ _ anchor hanchor a b seed label opening
    (fun role checks answers depth starts cap => prog_provision C n (.str "alice-to-bob")
      (.obj .other) (.obj .other) (.bool true) (.bool false) (by simp) (.staged b) role seed label
      checks answers opening depth starts cap)

/-- `Controller._stage`: `self._history()` runs as Python. -/
theorem prog_stage (v : Val) :
    (prog C (n+2)).1 "Controller.stage" [v] = enc <$> Controller.stage := by
  rw [prog_fst,progTree_stage]
  exact Controller_stage_sem C _ _ v (prog_history C n v)

theorem prog_live (s : Ref) :
    (prog C (n+2)).1 "Endpoint.live" [enc s] = enc <$> Endpoint.live s := by
  rw [prog_fst,progTree_live]
  exact Endpoint_live_sem C _ _ s (prog_kept C n)

theorem prog_step (r : Ref) (act : M Out) :
    (prog C (n+2)).2 "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act := by
  rw [prog_snd,progGens_step]
  exact Endpoint_step_sem C _ _ r act (prog_anchored C n) (prog_writeAnchor C n)

theorem prog_grant (s : Ref) (k : Nat) (material : Material) :
    (prog C (n+2)).1 "Endpoint.grant" [enc s, enc k, enc material] =
      enc <$> Endpoint.grant s k material := by
  rw [prog_fst,progTree_grant]
  exact Endpoint_grant_sem C _ _ s k material (prog_children C n)

theorem prog_rotationAllowed (s : Ref) :
    (prog C (n+2)).1 "Core.rotationAllowed" [enc s] = enc <$> Core.rotationAllowed s := by
  rw [prog_fst,progTree_rotationAllowed]
  exact Core_rotationAllowed_sem C _ _ s (prog_transition C n)

theorem prog_localBatch (ep : Ref) (names : List Nat) :
    (prog C (n+2)).1 "localBatch" [enc ep, enc names] = enc <$> localBatch ep names := by
  rw [prog_fst,progTree_localBatch]
  exact localBatch_sem C _ _ ep names (fun x k => prog_takeChunk C n x k .local) (prog_released C n)

/-- `Controller._commit` with `names=()`, as `_publish` calls it with its default. -/
theorem prog_commit (v : Val) (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat) :
    (prog C (n+2)).1 "Controller.commit" [v, enc epoch, enc serial, enc marks, enc pending,
      .tuple []] = enc <$> Controller.commit epoch serial marks pending [] := by
  rw [prog_fst,progTree_commit]
  exact Controller_commit_sem C _ _ v epoch serial marks pending [] (.tuple []) rfl
    (fun pair owner s label =>
      prog_witness_commit C n pair epoch serial marks owner s pending label)

/-- The whole call tree of `Controller.revoke`, from every environment and every world: its call
of `site_ledger.witness(..., revoke=True)` runs as Python (`witness_revoke`), with the registry
path of the controller, the placeholder `.obj .other`, and `self._registry is not None` is the
table leaf `true`. The two `except Exception as exc` of `revoke` are catching `try` statements
(`Stmt.tryExcept`), which catch every exception of the model. Python returns `None`. -/
theorem controller_revoke_composed (v : Val) :
    (prog C (n+2)).1 "Controller.revoke" [v] = enc <$> Controller.revoke := by
  rw [prog_fst,progTree_revoke]
  exact Controller_revoke_sem C _ _ v (prog_witness_revoke C n)

/-! ### Level 3 -/

/-- The whole call tree of `Controller._fail`, from every environment and every world: it calls
`revoke`, run as Python (`controller_revoke_composed`), and raises; the dump writes its
`except Exception as exc: raise RuntimeError(...) from exc` as the call alone. Python never
returns a value here. -/
theorem controller_fail_composed (v reason : Val) :
    (prog C (n+3)).1 "Controller.fail" [v, reason] = (Controller.fail : M Val) := by
  rw [prog_fst,progTree_fail]
  exact Controller_fail_sem C _ _ v reason (controller_revoke_composed C n v)

theorem prog_stream (s : Ref) (ρ : Role) :
    (prog C (n+3)).1 "Core.stream" [enc s, enc ρ] = enc <$> Core.stream s ρ := by
  rw [prog_fst,progTree_stream]
  exact Core_stream_sem C _ _ s ρ (prog_side C (n+1)) (prog_live C n)

theorem prog_streamReceive (s : Ref) (k : Nat) (routes : List (Nat × Bytes)) (tag : Bytes) :
    (prog C (n+3)).1 "Endpoint.streamReceive" [enc s, enc k, enc routes, enc tag] =
      enc <$> Endpoint.streamReceive C s k routes tag := by
  rw [prog_fst,progTree_streamReceive]
  exact Endpoint_streamReceive_sem C _ _ s k routes tag (prog_grant C n) (prog_takeMask C (n+1))
    (prog_fromRaw C (n+1)) (prog_wireId C (n+1))

theorem prog_streamAnswer (s : Ref) (k : Nat) (echo : Bytes) :
    (prog C (n+3)).1 "Endpoint.streamAnswer" [enc s, enc k, enc echo] =
      enc <$> Endpoint.streamAnswer s k echo := by
  rw [prog_fst,progTree_streamAnswer]
  exact Endpoint_streamAnswer_sem C _ _ s k echo (prog_grant C n)

theorem prog_nextParent (s : Ref) :
    (prog C (n+3)).1 "Endpoint.nextParent" [enc s] = enc <$> Endpoint.nextParent s := by
  rw [prog_fst,progTree_nextParent]
  exact Endpoint_nextParent_sem C _ _ s (prog_step C n)

theorem prog_sessionLimits (s : Ref) :
    (prog C (n+3)).1 "Endpoint.sessionLimits" [enc s] = enc <$> Endpoint.sessionLimits s := by
  rw [prog_fst,progTree_sessionLimits]
  exact Endpoint_sessionLimits_sem C _ _ s (prog_step C n)

theorem prog_sweep (s : Ref) :
    (prog C (n+3)).1 "Endpoint.sweep" [enc s] = enc <$> Endpoint.sweep s := by
  rw [prog_fst,progTree_sweep]
  exact Endpoint_sweep_sem C _ _ s (prog_step C n)

theorem prog_paths (newAnchor : Val) (s newStore : Ref) :
    (prog C (n+3)).1 "Endpoint.paths" [enc s, enc newStore, newAnchor] =
      (fun b => Val.tuple [enc b, newAnchor]) <$> Endpoint.paths s newStore := by
  rw [prog_fst,progTree_paths]
  exact Endpoint_paths_sem C _ _ newAnchor s newStore (prog_step C n)

/-- `_finish` on the record that was read, or on `None`, which raises. -/
theorem prog_endpointFinish_opt (s : Ref) (record : Option Handover) :
    (prog C (n+1)).1 "Endpoint.finish" [enc s, enc record] =
      (need record >>= fun h => enc <$> Endpoint.finish s h) := by
  cases record with
  | none =>
    rw [prog_fst,progTree_endpointFinish]
    simp [run,argsEnv,exec,execOne,evalL,evalE,lookupM,Endpoint_finishAst,need,decM,Dec.dec]
  | some h => exact (prog_endpointFinish C n s h).trans (by simp [need])

/-- `Endpoint.hand_over`, as `Core.offer_rotation` calls it with `again=False`, for an anchor path
that is not `None`. -/
theorem prog_handOver (a b : Ref) (anchor : Val) (hanchor : anchor ≠ .none) :
    (prog C (n+4)).1 "Endpoint.handOver" [enc a, enc b, anchor, .bool false] =
      enc <$> Endpoint.handOver C a b := by
  rw [prog_fst,progTree_handOver]
  exact Endpoint_handOver_sem C _ _ anchor a b (prog_step C (n+1)) (prog_samePlace C (n+2) anchor)
    (prog_endpointFinish_opt C (n+2)) (prog_live C (n+1)) (prog_paths C n anchor)
    (fun s v => prog_successor C (n+2) v s)
    (fun s b seed label k m old => prog_newStore C (n+1) anchor hanchor s b seed label (some (k,m,old)))
    (fun s k => prog_takeChunk C (n+2) s k .ticket)
    (fun s label d b => prog_remember C (n+2) (.obj .other) (.obj .other) anchor s true label d b)
    (prog_sweep C n)

/-- `Endpoint.take_over`, for an anchor path that is not `None`. -/
theorem prog_takeOver (a : Ref) (t : Bytes) (b : Ref) (anchor : Val) (hanchor : anchor ≠ .none) :
    (prog C (n+4)).1 "Endpoint.takeOver" [enc a, enc t, enc b, anchor] =
      enc <$> Endpoint.takeOver C a t b := by
  rw [prog_fst,progTree_takeOver]
  exact Endpoint_takeOver_sem C _ _ anchor a b t (prog_step C (n+1)) (prog_samePlace C (n+2) anchor)
    (prog_endpointFinish_opt C (n+2)) (prog_live C (n+1)) (prog_parseFrame C (n+2))
    (prog_paths C n anchor) (fun s v => prog_successor C (n+2) v s)
    (fun s b seed label => prog_newStore C (n+1) anchor hanchor s b seed label none)
    (fun s k => prog_takeChunk C (n+2) s k .ticket)
    (fun s label d b => prog_remember C (n+2) (.obj .other) (.obj .other) anchor s false label d b)
    (prog_sweep C n)

/-- `open_with_receipt`, from every environment and every world. -/
theorem prog_openWithReceipt (s : Ref) (tag : Bytes) (oldSession : Nat) :
    (prog C (n+3)).1 "Endpoint.openWithReceipt" [enc s, enc tag, enc oldSession] =
      enc <$> Endpoint.openWithReceipt C s tag oldSession := by
  rw [prog_fst,progTree_openWithReceipt]
  exact Endpoint_openWithReceipt_sem C _ _ s tag oldSession (prog_step C n)

/-- `status()` of a handle whose role is Alice and whose start counter is within its cap. -/
theorem prog_status (s : Ref) :
    EqOn (fun w => RoleIs s .alice w ∧ StartsWithinCap s w)
      ((prog C (n+3)).1 "Core.status" [enc s]) (enc <$> Core.status s) := by
  rw [prog_fst,progTree_status]
  exact Core_status_sem C _ _ s (prog_step C n) (prog_transition C (n+1))

/-- `status()` of a handle whose role is Bob. -/
theorem prog_status_bob (s : Ref) :
    EqOn (RoleIs s .bob) ((prog C (n+3)).1 "Core.status" [enc s]) (encBob <$> Core.status s) := by
  rw [prog_fst,progTree_status]
  exact Core_status_bob C _ _ s (prog_step C n) (prog_transition C (n+1))

/-- The call tree of `Endpoint.start`, from every environment and world. -/
theorem endpoint_start_composed (s : Ref) (k : Nat) :
    (prog C (n+3)).1 "Endpoint.start" [enc s, enc k] = enc <$> Endpoint.start C s k := by
  rw [prog_fst,progTree_endpointStart]
  simp only [List.length_cons,List.length_nil,↓reduceIte]
  exact Endpoint_start_sem C _ _ _ s k (prog_live C n) (prog_spendStart C (n+1))
    (prog_takeMask C (n+1)) (prog_children C (n+1)) (prog_fromRaw C (n+1)) (prog_wireId C (n+1))
    (prog_step C n)

/-- `Controller._publish` with its default `names=()`, as `settle`, `__init__` and the wrapper of
`_guard` call it, on the
worlds where the policy row agrees with the controller memory and the serial (`PolicyAgrees`):
Python calls `self._floor()` only then, the translation always. -/
theorem prog_publish (v : Val) (serial : Nat) :
    EqOn (PolicyAgrees serial) ((prog C (n+3)).1 "Controller.publish" [v, enc serial, .tuple []])
      (enc <$> Controller.publish serial []) := by
  rw [prog_fst,progTree_publish]
  exact Controller_publish_sem C _ _ v serial [] (.tuple []) (prog_marksOf C (n+1))
    (prog_floor C (n+1) v) (prog_stage C n v)
    (fun epoch marks pending => prog_commit C n v epoch serial marks pending)

/-! ### Level 4 -/

/-- `status()` on this table, for both roles (`Core_status_sem`, `Core_status_bob`). -/
theorem prog_statusSpec : StatusSpec (prog C (n+3)).1 := ⟨prog_status C n, prog_status_bob C n⟩

/-- `Core._active`, from every environment and world: Python calls `status()` only on a handle
of Bob. -/
theorem prog_active (s : Ref) :
    (prog C (n+4)).1 "Core.active" [enc s] = enc <$> Core.active s := by
  rw [prog_fst,progTree_active]
  exact Core_active_sem C _ _ s (prog_status_bob C n)

/-- `Core._settled`, on the worlds where the start counter of the handle is within its cap if the
handle is Alice's. -/
theorem prog_settled (s : Ref) :
    EqOn (fun w => RoleIs s .alice w → StartsWithinCap s w)
      ((prog C (n+4)).1 "Core.settled" [enc s]) (enc <$> Core.settled s) := by
  rw [prog_fst,progTree_settled]
  exact Core_settled_sem C _ _ s (prog_statusSpec C n)

/-- The call tree of `Controller._select`, on the worlds where the start counter of the
controller's second handle is within its cap if that handle is Alice's (the condition of
`Core_status_sem` for `status()["state"]` on it; none for a handle of Bob). Python's `_select`
returns `None`; the translation returns the checked names. -/
theorem controller_select_composed (v : Val) (names : Loose (List (Loose Int))) :
    EqOn (fun w => RoleIs w.ctl.b .alice w → StartsWithinCap w.ctl.b w)
      ((prog C (n+4)).1 "Controller.select" [v, enc names])
      ((fun _ => Val.none) <$> Controller.select names) := by
  rw [prog_fst,progTree_select]
  exact Controller_select_sem C _ _ v names (prog_statusSpec C n) (prog_step C (n+1))

theorem prog_receiveRound (s : Ref) (frames : List Bytes) :
    (prog C (n+4)).1 "Endpoint.receiveRound" [enc s, enc frames] =
      enc <$> Endpoint.receiveRound C s frames := by
  rw [prog_fst,progTree_receiveRound]
  exact Endpoint_receiveRound_sem C _ _ s frames (prog_live C (n+1)) (prog_streamReceive C n)
    (prog_children C (n+2)) (prog_parseFrame C (n+2)) (prog_step C (n+1))

theorem prog_confirm (s : Ref) (frame : Bytes) :
    (prog C (n+4)).1 "Endpoint.confirm" [enc s, enc frame] = enc <$> Endpoint.confirm s frame := by
  rw [prog_fst,progTree_confirm]
  exact Endpoint_confirm_sem C _ _ s frame (prog_live C (n+1)) (prog_streamAnswer C n)
    (prog_parseFrame C (n+2)) (prog_step C (n+1))

/-- `Core.settle`, on the worlds where the start counter of the handle is within its cap if the
handle is Alice's. -/
theorem prog_coreSettle (s : Ref) (fence : Spot) :
    EqOn (fun w => RoleIs s .alice w → StartsWithinCap s w)
      ((prog C (n+4)).1 "Core.settle" [enc s, enc fence]) (enc <$> Core.settle s fence) := by
  rw [prog_fst,progTree_coreSettle]
  exact Core_settle_sem C _ _ s fence (prog_stream C n) (prog_statusSpec C n) (prog_step C (n+1))

theorem prog_prepareRotation (s : Ref) :
    (prog C (n+4)).1 "Core.prepareRotation" [enc s] = enc <$> Core.prepareRotation s := by
  rw [prog_fst,progTree_prepareRotation]
  exact Core_prepareRotation_sem C _ _ s (prog_rotationAllowed C (n+1)) (prog_stream C n)
    (prog_step C (n+1))

theorem prog_resume (s : Ref) (session generation : Nat) :
    (prog C (n+4)).1 "Core.resume" [enc s, enc session, enc generation] =
      enc <$> Core.resume s session generation := by
  rw [prog_fst,progTree_resume]
  exact Core_resume_sem C _ _ s session generation (prog_stream C n) (prog_step C (n+1))

theorem prog_endpointOpen (path anchor : Val) (s : Ref) (minimum : Nat) :
    (prog C (n+4)).1 "Endpoint.open" [enc s, path, anchor, enc minimum] =
      enc <$> Endpoint.open s minimum := by
  rw [prog_fst,progTree_endpointOpen]
  exact Endpoint_open_sem C _ _ path anchor s minimum (prog_anchored C (n+2)) (prog_sweep C n)
    (prog_writeAnchor C (n+2))

theorem prog_authorize (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+4)).1 "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r) := by
  rw [prog_fst,progTree_authorize]
  exact Controller_authorize_sem C _ _ v r (prog_identities C (n+2)) (prog_floor C (n+2))
    (prog_witness_auth C (n+2)) (prog_status C n) (prog_status_bob C n)

/-- The call tree of `Core.start`, from every world in which the start counter of the handle is
within its cap. -/
theorem core_start_composed (s : Ref) :
    EqOn (StartsWithinCap s) ((prog C (n+4)).1 "Core.start" [enc s]) (enc <$> Core.start C s) := by
  rw [prog_fst,progTree_coreStart]
  exact Core_start_sem C _ _ s (prog_side C (n+2)) (prog_live C (n+1)) (prog_status C n)
    (prog_nextParent C n) (endpoint_start_composed C n)

/-! ### Level 5 -/

/-- `Core(store, anchor, minimum=m)`: `Endpoint.__init__` and `session_limits` run as Python. -/
theorem prog_coreOpen (store anchor : Val) (s : Ref) (minimum : Nat) :
    (prog C (n+5)).1 "Core.open" [enc s, store, anchor, enc minimum] =
      enc <$> Core.open s minimum := by
  rw [prog_fst,progTree_coreOpen]
  exact Core_open_sem C _ _ store anchor s minimum (prog_endpointOpen C n) (prog_sessionLimits C (n+1))

theorem prog_fence (s : Ref) (attempt : Spot) :
    (prog C (n+5)).1 "Core.fence" [enc s, enc attempt] = enc <$> Core.fence s attempt := by
  rw [prog_fst,progTree_fence]
  exact Core_fence_sem C _ _ s attempt (prog_active C n) (prog_stream C (n+1)) (prog_step C (n+2))

/-- `Core.issue_local`, on the worlds where the start counter of the handle is within its cap if
the handle is Alice's (the condition of `_settled`). -/
theorem prog_issueLocal (s : Ref) (blocks : Nat) :
    EqOn (fun w => RoleIs s .alice w → StartsWithinCap s w)
      ((prog C (n+5)).1 "Core.issueLocal" [enc s, enc blocks]) (enc <$> Core.issueLocal s blocks) := by
  rw [prog_fst,progTree_issueLocal]
  exact Core_issueLocal_sem C _ _ s blocks (prog_settled C n) (prog_stream C (n+1))
    (prog_localBatch C (n+2)) (prog_step C (n+2))

theorem prog_fetchLocal (s : Ref) (request : Batch) :
    (prog C (n+5)).1 "Core.fetchLocal" [enc s, enc request] =
      enc <$> Core.fetchLocal s request := by
  rw [prog_fst,progTree_fetchLocal]
  exact Core_fetchLocal_sem C _ _ s request (prog_active C n) (prog_stream C (n+1))
    (prog_localBatch C (n+2)) (prog_step C (n+2))

theorem prog_coreReceive (s : Ref) (routes : Loose (List (Loose Bytes))) :
    (prog C (n+5)).1 "Core.receive" [enc s, enc routes] = enc <$> Core.receive C s routes := by
  rw [prog_fst,progTree_coreReceive]
  exact Core_receive_sem C _ _ s routes (prog_active C n) (prog_side C (n+3))
    (prog_roundFrames C (n+3)) (prog_receiveRound C n)

theorem prog_coreFinish (s : Ref) (ack : Loose Bytes) :
    (prog C (n+5)).1 "Core.finish" [enc s, enc ack] = enc <$> Core.finish s ack := by
  rw [prog_fst,progTree_coreFinish]
  exact Core_finish_sem C _ _ s ack (prog_side C (n+3)) (prog_confirm C n)

/-- The undecorated `Controller.start` (the `operation` of its `_guard`): the call tree of the
dumped body gives the encoded result of the translation's body `startBody`, from every world in
which the start counter of the controller's first handle is within its cap. -/
theorem prog_startWrapped (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+5)).1 "Controller.start.__wrapped__" [v, enc r]) (enc <$> startBody C r) := by
  rw [prog_fst,progTree_startWrapped]
  exact Controller_start_body C _ _ v r (prog_authorize C n) (core_start_composed C n)

/-- The undecorated `Controller.recover_prefix`: the call tree of the dumped body gives the
encoded result of the translation's body `recoverPrefixBody`, from every world in which the start
counter of the controller's first handle is within its cap. -/
theorem prog_recoverPrefixWrapped (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+5)).1 "Controller.recoverPrefix.__wrapped__" [v, enc r])
      (enc <$> recoverPrefixBody r) := by
  rw [prog_fst,progTree_recoverPrefixWrapped]
  exact Controller_recoverPrefix_sem C _ _ v r (prog_authorize C n) (prog_statusSpec C (n+1))
    (prog_step C (n+2))

/-! ### Level 6 -/

/-- The whole call tree of `Controller.start`, from every environment and from every world in
which the start counter of the controller's first handle is within its cap
(`StartsWithinCap w.ctl.a w`). The decorator `_guard` runs as Python (`guardAst`): the wrapper
calls the undecorated method, then the dumped `_publish` with the serial of the request, whose
calls (`_marks`, `_floor`, `_stage`, `_commit`, `witness`) run as Python. `_publish` agrees with
the translation because `_authorize` leaves the policy row agreeing with the controller memory and
the serial (`authorize_agrees`) and `Core.start` keeps the row, the pair and the epoch
(`okInto_startBody`). -/
theorem controller_start_composed (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w) ((prog C (n+6)).1 "Controller.start" [v, enc r])
      (enc <$> Controller.start C r) := by
  rw [prog_fst,progTree_controllerStart,run_guardAst,start_guard]
  exact eqOn_guardAst enc enc r (prog_startWrapped C n v r) (okInto_startBody C r)
    (prog_publish C (n+2) v (serialOf r))

/-- The whole call tree of `Controller.recover_prefix`, from every environment and from every
world in which the start counter of the controller's first handle is within its cap
(`StartsWithinCap w.ctl.a w`, the condition of `_authorize`). The decorator `_guard` runs as
Python, with the dumped `_publish` after the body, as for `controller_start_composed`
(`okInto_recoverPrefixBody`). The read `status()["outstanding"]` runs `status()` as Python and
takes one component of its value (`statusKey`). -/
theorem controller_recoverPrefix_composed (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+6)).1 "Controller.recoverPrefix" [v, enc r])
      (enc <$> Controller.recoverPrefix r) := by
  rw [prog_fst,progTree_recoverPrefix,run_guardAst,recoverPrefix_guard]
  exact eqOn_guardAst enc enc r (prog_recoverPrefixWrapped C n v r) (okInto_recoverPrefixBody r)
    (prog_publish C (n+2) v (serialOf r))

/-- The whole call tree of `Controller.__init__`, from every environment and world. Neither the
keyword-only `registry` nor `root` is read: the site-mode test is a refusal the environment may
choose, and `self._registry` is the placeholder `.obj .other`, a configured path, whatever
`registry` is (a fact of the model). Python's behaviour with `registry=None` is outside. The two calls of `site_ledger.witness` (on a revoked policy, and the claim) run with
the registry path of the controller, the placeholder `.obj .other`. The constructors
`Core(*_files(...), minimum=...)` run `Core.__init__` as Python, and with it `Endpoint.__init__` and
`session_limits`. -/
theorem controller_open_composed (v root registry : Val) (pair : Loose Nat) :
    (prog C (n+6)).1 "Controller.open" [v, root, enc pair, registry] =
      enc <$> Controller.open pair := by
  rw [prog_fst,progTree_controllerOpen]
  exact M.ext fun e w => Controller_open_sem C _ _ v root registry pair (prog_floor C (n+4) v)
    (prog_history C (n+4) v) (prog_close C (n+4) v) (prog_publish C (n+2) v) (prog_coreOpen C n)
    (prog_identities C (n+4)) (prog_witness_revoke C (n+4)) (prog_witness_claim C (n+4)) e w trivial

/-- The call tree of `provision_pair`, from every environment and world, for a registry path
other than `None` (the profile fact `registry is not None` of the dump) and
`1 ≤ label + sessions` (the last label of `reserve` is not negative). The calls of `create` and the constructors of the two
`with Core(...)` blocks run as Python; `create` calls `provision`, run as Python. -/
theorem provisionPair_composed (root registry : Val) (hreg : registry ≠ .none)
    (client purpose label limit starts sessions : Nat) (hpos : 1 ≤ label + sessions) :
    (prog C (n+6)).1 "provisionPair"
      [root, enc client, enc purpose, enc label, enc limit, enc starts, enc sessions, registry] =
    enc <$> provisionPair client purpose label limit starts sessions := by
  rw [prog_fst,progTree_provisionPair]
  exact provisionPair_sem C _ _ root registry client purpose label limit starts sessions hpos
    (prog_identities C (n+4)) (prog_marksOf C (n+4)) (prog_create C (n+3) _ (by simp)) (prog_coreOpen C n)
    (fun path x0 x1 x2 h => prog_reserve C (n+4) path x0 x1 x2 h)
    (fun pair marks initial => prog_witness_provision C (n+4) registry hreg pair marks initial)

/-- The whole call tree of `Controller.settle`, both branches, from every environment and from
every world in which the start counter of the controller's first handle is within its cap
(`StartsWithinCap w.ctl.a w`, the condition of `_authorize`), for any `retire_pair` and a Python
value `position` that decodes to the position `pos` (`hpos`). With `retire_pair=True` and an
outstanding name below 12, Python calls `Controller.revoke`, run as Python
(`controller_revoke_composed`), and returns the string `'retired'` where the translation
returns `true`; after an application settlement it returns `None` where the translation returns
`false` (`settleVal`). The reads `status()["outstanding"]` (here and in `Core.settle`) and
`status()["state"]` (in `Core._active`) run `status()` as Python and take one component of its
value (`statusKey`). `self._floor()` in the transaction of `_publish` and `self._history()` in
`_stage` run as Python; leaves of the dump compute `any(...)` and the membership test over their
values. -/
theorem controller_settle_composed (v : Val) (r : Loose Request) (position : Val)
    (pos : Loose Position) (hpos : (Dec.dec position : Option (Loose Position)) = some pos)
    (retire_pair : Loose Bool) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+6)).1 "Controller.settle" [v, enc r, position, enc retire_pair])
      (settleVal <$> Controller.settle r pos retire_pair) := by
  rw [prog_fst,progTree_controllerSettle]
  exact Controller_settle_sem C _ _ v r position pos hpos retire_pair (prog_authorize C (n+1))
    (controller_revoke_composed C (n+3) v) (prog_statusSpec C (n+2)) (prog_fence C n)
    (prog_coreSettle C (n+1)) (prog_publish C (n+2) v)


/-- The undecorated `Controller.receive`: the call tree of the dumped body gives the encoded
result of the translation's body `receiveBody`, from every world in which the start counter of
the controller's first handle is within its cap. -/
theorem prog_receiveWrapped (v : Val) (r : Loose Request) (frames : Loose (List (Loose Bytes))) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+6)).1 "Controller.receive.__wrapped__" [v, enc r, enc frames])
      (enc <$> receiveBody C r frames) := by
  rw [prog_fst,progTree_receiveWrapped]
  exact Controller_receive_sem C _ _ v r frames (prog_authorize C (n+1)) (prog_statusSpec C (n+2))
    (prog_coreReceive C n)

/-- The undecorated `Controller.finish`: the call tree of the dumped body gives the encoded result
of the translation's body `finishBody`, from every world in which the start counter of the
controller's first handle is within its cap. -/
theorem prog_finishWrapped (v : Val) (r : Loose Request) (ack : Loose Bytes) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+6)).1 "Controller.finish.__wrapped__" [v, enc r, enc ack])
      (enc <$> finishBody r ack) := by
  rw [prog_fst,progTree_finishWrapped]
  exact Controller_finish_sem C _ _ v r ack (prog_authorize C (n+1)) (prog_coreFinish C n)

/-! ### Level 7 -/

/-- The whole call tree of `Controller.receive`, from every environment and from every world in
which the start counter of the controller's first handle is within its cap
(`StartsWithinCap w.ctl.a w`, the condition of `_authorize`; `Core.receive` and its subtree hold
on every world). The decorator `_guard` runs as Python, with the dumped `_publish` after the body,
as for `controller_start_composed` (`okInto_receiveBody`). The reads `status()["state"]` (here and
in `Core._active`) run `status()` as Python and take one component of its value
(`statusKey`). -/
theorem controller_receive_composed (v : Val) (r : Loose Request)
    (frames : Loose (List (Loose Bytes))) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+7)).1 "Controller.receive" [v, enc r, enc frames])
      (enc <$> Controller.receive C r frames) := by
  rw [prog_fst,progTree_controllerReceive,run_guardAst3 _ _ _ "frames" (by decide) (by decide),
    receive_guard]
  exact eqOn_guardAst enc enc r (prog_receiveWrapped C n v r frames) (okInto_receiveBody C r frames)
    (prog_publish C (n+3) v (serialOf r))

/-- The whole call tree of `Controller.finish`, from every environment and from every world in
which the start counter of the controller's first handle is within its cap
(`StartsWithinCap w.ctl.a w`, the condition of `_authorize`; `Core.finish` and its subtree hold
on every world). The decorator `_guard` runs as Python, with the dumped `_publish` after the body,
as for `controller_start_composed` (`okInto_finishBody`). -/
theorem controller_finish_composed (v : Val) (r : Loose Request) (ack : Loose Bytes) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((prog C (n+7)).1 "Controller.finish" [v, enc r, enc ack])
      (enc <$> Controller.finish r ack) := by
  rw [prog_fst,progTree_controllerFinish,run_guardAst3 _ _ _ "ack" (by decide) (by decide),
    finish_guard]
  exact eqOn_guardAst enc enc r (prog_finishWrapped C n v r ack) (okInto_finishBody r ack)
    (prog_publish C (n+3) v (serialOf r))

end

end Program
end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
