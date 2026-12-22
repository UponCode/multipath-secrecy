import Python.ControllerStart
import Python.Methods.ControllerLemmas
set_option autoImplicit false

/-!
# The decorator `_guard` as Python

`pilot/controller.py` decorates `start`, `receive`, `finish`, `recover_prefix` and `offer` of
`Controller` with `_guard`:

```
def _guard(operation):
    @wraps(operation)
    def guarded(self, req, *args, **kwargs):
        result = operation(self, req, *args, **kwargs)
        self._publish(req.serial)
        return result
    return guarded
```

The dump does not cover decorators. `guardAst` is the body of `guarded` written by hand as syntax
of `Python.Sem`; `scripts/python_dump.py` compares the text of `_guard` with a stored hash
(`guard_source`, step 4 of `scripts/check.sh`), so a change of the text of `_guard` fails the
check, as does a change of which methods of `Controller` carry the bare decorator `_guard`. That
`guardAst` renders the text is checked by reading. The binding of `wraps`, the
other decorators and a rebinding of `_guard` in the module or the class are covered by the hash of
everything outside the function bodies (`host_table.SKELETONS`). The list of wrapped methods in `progTree` is kept in step with
`GUARDED` by hand. The call `operation(...)` is the
call of the undecorated method, which the table of `Python.Program` names `<method>.__wrapped__`
(the attribute that `functools.wraps` sets), and `self._publish(req.serial)` is read as the
dumped `settle` reads it (`settle_publish_call`).

The translation's `Controller.guard` runs the body, then `Controller.publish`. Python's `_publish`
agrees with it on the worlds where the policy row agrees with the controller memory and the
serial (`PolicyAgrees`, `Controller_publish_sem`). The bodies of `start`, `receive`, `finish` and
`recover_prefix` begin with `_authorize`, which leaves the row so (`authorize_agrees`), and what
follows keeps the row, the pair and the epoch of the controller memory on every successful run
(`PolKeep`: `polKeep_coreStart`, `polKeep_coreReceive`, `polKeep_coreFinish`). So every
successful run of these bodies ends in a world of `PolicyAgrees` (`okInto_startBody` and the
others), and `eqOn_guardAst` carries an agreement of a body over to the decorated method with no
further condition.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-! ### The wrapper -/

variable [Stop] in
/-- `req.serial`, as the dumped `settle` reads it in `self._publish(req.serial)`
(`settle_publish_call`): a leaf of the dump whose meaning is `serialOf` of the decoded request. -/
def reqSerialAst : Expr :=
  .leaf (fun vs => match vs with
    | [req] => do let req ← (decM req : M (Loose Request)); pure (enc (serialOf req))
    | _ => bad) [.name "req"]

variable [Stop] in
/-- The dumped `settle` ends with `self._publish(req.serial)`, written with `reqSerialAst` and the
default `names=()`, which the dump passes as the empty tuple. -/
theorem settle_publish_call (C : Crypto) :
    (Controller_settleAst C).getLast? =
      some (.expr (.call "Controller.publish" [.name "self", reqSerialAst, .tuple []])) := rfl

variable [Stop] in
/-- The body of `guarded` in `_guard` (`pilot/controller.py`), as syntax of `Python.Sem` written
by hand (`scripts/python_dump.py` locks the text of `_guard`):

```
result = operation(self, req, *args, **kwargs)
self._publish(req.serial)
return result
```

`op` is the name under which the table holds `operation`, the undecorated method, and `ps` are
the parameters of that method, `self` and `req` first. A call in the table passes its arguments
positionally, so `*args` is the rest of `ps` and `**kwargs` is empty; `guarded` binds the same
parameters and passes them on in order. `self._publish(req.serial)` is the call of the dumped
`_publish` with the default `names=()`, as in the dumped `settle`. -/
def guardAst (op : String) (ps : List String) : List Stmt :=
  [.assign ["result"] (.call op (ps.map .name)),
    .expr (.call "Controller.publish" [.name "self", reqSerialAst, .tuple []]),
    .ret (.name "result")]

variable [Stop] in
/-- `guarded` of a method with the parameters `self, req`: the call of the method, then
`_publish` with the serial of the request, then the method's value. -/
theorem run_guardAst (meth : Methods) (gens : Gens) (op : String) (self : Val)
    (req : Loose Request) :
    run meth gens ["self", "req"] (guardAst op ["self", "req"]) [self, enc req] =
      (meth op [self, enc req] >>= fun x =>
        meth "Controller.publish" [self, enc (serialOf req), .tuple []] >>= fun _ => pure x) := by
  simp [run,guardAst,reqSerialAst,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,
    Out.andThen,Out.value]

variable [Stop] in
/-- `guarded` of a method with the parameters `self, req, a`. -/
theorem run_guardAst3 (meth : Methods) (gens : Gens) (op a : String) (ha : a ≠ "self")
    (hb : a ≠ "req") (self : Val) (req : Loose Request) (y : Val) :
    run meth gens ["self", "req", a] (guardAst op ["self", "req", a]) [self, enc req, y] =
      (meth op [self, enc req, y] >>= fun x =>
        meth "Controller.publish" [self, enc (serialOf req), .tuple []] >>= fun _ => pure x) := by
  simp [run,guardAst,reqSerialAst,argsEnv,exec,execOne,evalE,evalL,lookupM,bindNames,Locals.set,
    Out.andThen,Out.value,ha,hb]

/-! ### What the bodies keep after `_authorize` -/

theorem still_coin : Still coin := by
  intro e w
  unfold coin
  split <;> rfl

theorem still_xorB (x y : Bytes) : Still (xorB x y) := by
  unfold xorB
  exact still_ite _ (still_pure _) still_raise

theorem polKeep_mapEach {α β : Type} (f : α → M β) (hf : ∀ x, PolKeep (f x)) :
    ∀ xs, PolKeep (mapEach f xs)
  | [] => polKeep_of_still (still_pure _)
  | x :: xs => by
    unfold mapEach
    exact polKeep_bind (hf x) fun _ => polKeep_bind (polKeep_mapEach f hf xs) fun _ =>
      polKeep_of_still (still_pure _)

theorem polKeep_addMasks (r : Ref) : ∀ xs, PolKeep (Sql.addMasks r xs)
  | [] => polKeep_of_still (still_pure _)
  | (i,x) :: xs => by
    unfold Sql.addMasks
    exact polKeep_bind (polKeep_addMasks r xs) fun _ => polKeep_dev _ _

/-- Keeping `polSig`, by the structure of a program, with reducible matching only (large bodies
make the unfolding of `pol_keep` slow). -/
syntax "guard_keep" : tactic
macro_rules
  | `(tactic| guard_keep) => `(tactic| first
    | with_reducible exact polKeep_of_still (still_pure _)
    | with_reducible exact polKeep_of_still still_raise
    | with_reducible exact polKeep_of_still (still_attr _ _)
    | with_reducible exact polKeep_of_still (still_ask _ _)
    | with_reducible exact polKeep_of_still (still_self _)
    | with_reducible exact polKeep_of_still (still_look _)
    | with_reducible exact polKeep_of_still (still_row _)
    | with_reducible exact polKeep_of_still still_coin
    | with_reducible exact polKeep_of_still (still_xorB _ _)
    | with_reducible exact polKeep_of_still (still_need _)
    | with_reducible exact polKeep_of_still (still_loose_need _)
    | with_reducible exact polKeep_setAttr _ _ | with_reducible exact polKeep_exec _ _
    | with_reducible exact polKeep_dev _ _ | with_reducible exact polKeep_setDev _ _
    | with_reducible exact polKeep_guarded _ _ _ | with_reducible exact polKeep_status _
    | with_reducible exact polKeep_addMasks _ _
    | (with_reducible refine polKeep_step _ ?_; guard_keep)
    | (with_reducible refine polKeep_transaction _ ?_; guard_keep)
    | ((with_reducible refine polKeep_bind ?_ fun _ => ?_) <;> guard_keep)
    | ((with_reducible refine polKeep_ite _ ?_ ?_) <;> guard_keep)
    | (with_reducible refine polKeep_each _ (fun _ _ => ?_) _ _; guard_keep)
    | (with_reducible refine polKeep_mapEach _ (fun _ => ?_) _; guard_keep)
    | (split <;> guard_keep))

theorem polKeep_grant (s : Ref) (k : Nat) (material : Material) :
    PolKeep (Endpoint.grant s k material) := by
  unfold Endpoint.grant children Sql.addChunk
  guard_keep

theorem polKeep_takeMask (s : Ref) (k : Nat) : PolKeep (Endpoint.takeMask s k) := by
  unfold Endpoint.takeMask Sql.mask Sql.dropMask
  guard_keep

macro_rules
  | `(tactic| guard_keep) => `(tactic| first
    | with_reducible exact polKeep_grant _ _ _ | with_reducible exact polKeep_takeMask _ _)

theorem polKeep_endpointStart (C : Crypto) (s : Ref) (k : Nat) :
    PolKeep (Endpoint.start C s k) := by
  unfold Endpoint.start Endpoint.live Endpoint.kept mayRefuse children wireId Endpoint.spendStart
    Endpoint.roundTag fromRaw Sql.addRecoveryPair Sql.addRecovery
  dsimp only
  guard_keep

theorem polKeep_coreStart (C : Crypto) (s : Ref) : PolKeep (Core.start C s) := by
  unfold Core.start Core.side Endpoint.live Endpoint.kept mayRefuse Endpoint.nextParent
    Sql.firstMask
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind (polKeep_status _) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind (polKeep_step _ ?_) fun name => ?_
  · guard_keep
  split
  · exact polKeep_of_still still_raise
  · exact polKeep_bind (polKeep_endpointStart _ _ _) fun _ => polKeep_of_still (still_need _)

theorem polKeep_streamReceive (C : Crypto) (s : Ref) (k : Nat) (routes : List (Nat × Bytes))
    (tag : Bytes) : PolKeep (Endpoint.streamReceive C s k routes tag) := by
  unfold Endpoint.streamReceive Endpoint.verify Endpoint.roundTag Sql.mask fromRaw wireId
    Sql.addRecovery
  dsimp only
  guard_keep

theorem polKeep_receiveRound (C : Crypto) (s : Ref) (frames : List Bytes) :
    PolKeep (Endpoint.receiveRound C s frames) := by
  unfold Endpoint.receiveRound Endpoint.live Endpoint.kept mayRefuse parseFrame children
  dsimp only
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind (polKeep_of_still (still_look _)) fun _ => ?_
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  exact polKeep_step _ (polKeep_bind (polKeep_of_still (still_ask _ _)) fun _ =>
    polKeep_ite _ (polKeep_of_still still_raise) (polKeep_streamReceive _ _ _ _ _))

theorem polKeep_twoFrames (x : Loose (List (Loose Bytes))) : PolKeep (twoFrames x) := by
  unfold twoFrames
  guard_keep

theorem polKeep_active (s : Ref) : PolKeep (Core.active s) := by
  unfold Core.active
  guard_keep

theorem polKeep_coreReceive (C : Crypto) (s : Ref) (routes : Loose (List (Loose Bytes))) :
    PolKeep (Core.receive C s routes) := by
  unfold Core.receive Core.side
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  exact polKeep_bind (polKeep_twoFrames _) fun _ => polKeep_bind (polKeep_active _) fun _ =>
    polKeep_receiveRound _ _ _

theorem polKeep_streamAnswer (s : Ref) (k : Nat) (echo : Bytes) :
    PolKeep (Endpoint.streamAnswer s k echo) := by
  unfold Endpoint.streamAnswer Sql.dropRecovery
  dsimp only
  guard_keep

theorem polKeep_confirm (s : Ref) (frame : Bytes) : PolKeep (Endpoint.confirm s frame) := by
  unfold Endpoint.confirm Endpoint.live Endpoint.kept mayRefuse parseFrame
  dsimp only
  refine polKeep_bind (polKeep_of_still (still_attr _ _)) fun _ => ?_
  refine polKeep_ite _ (polKeep_of_still still_raise) ?_
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  exact polKeep_step _ (polKeep_streamAnswer _ _ _)

theorem polKeep_coreFinish (s : Ref) (ack : Loose Bytes) : PolKeep (Core.finish s ack) := by
  unfold Core.finish Core.side
  refine polKeep_bind ?_ fun _ => ?_
  · guard_keep
  exact polKeep_bind (polKeep_of_still (still_loose_need _)) fun _ => polKeep_confirm _ _

macro_rules
  | `(tactic| guard_keep) => `(tactic| first
    | with_reducible exact polKeep_coreStart _ _ | with_reducible exact polKeep_coreReceive _ _ _
    | with_reducible exact polKeep_coreFinish _ _)

/-- A body that begins with `_authorize` and keeps `polSig` after it ends, on success, in a world
whose policy row agrees with the controller memory and the serial of the request. -/
theorem okInto_authorize_agrees {α : Type} {P : World → Prop} (req : Loose Request)
    {X : Unit → M α} (hX : ∀ u, PolKeep (X u)) :
    OkInto P (PolicyAgrees (serialOf req)) (Controller.authorize req >>= X) := by
  intro e w a e' w' _ hr
  rw [bind_run] at hr
  rcases h : Controller.authorize req e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok u =>
    exact agrees_polSig (hX u e₁ w₁ a e' w' hr) (authorize_agrees req e w u e₁ w₁ trivial h)
  | raised => cases hr
  | died => cases hr

/-! The four bodies end, on success, in a world whose policy row agrees with the serial of the
request: `_authorize` makes it so, and what follows keeps the row, the pair and the epoch. -/

theorem okInto_startBody {P : World → Prop} (C : Crypto) (req : Loose Request) :
    OkInto P (PolicyAgrees (serialOf req)) (startBody C req) := by
  unfold startBody
  exact okInto_authorize_agrees req fun _ => by guard_keep

theorem okInto_receiveBody {P : World → Prop} (C : Crypto) (req : Loose Request)
    (frames : Loose (List (Loose Bytes))) :
    OkInto P (PolicyAgrees (serialOf req)) (receiveBody C req frames) := by
  unfold receiveBody
  exact okInto_authorize_agrees req fun _ => by guard_keep

theorem okInto_finishBody {P : World → Prop} (req : Loose Request) (ack : Loose Bytes) :
    OkInto P (PolicyAgrees (serialOf req)) (finishBody req ack) := by
  unfold finishBody
  exact okInto_authorize_agrees req fun _ => by guard_keep

theorem okInto_recoverPrefixBody {P : World → Prop} (req : Loose Request) :
    OkInto P (PolicyAgrees (serialOf req)) (recoverPrefixBody req) := by
  unfold recoverPrefixBody Sql.recovery Sql.mask
  exact okInto_authorize_agrees req fun _ => by guard_keep

/-! ### The decorated method -/

/-- `guarded` agrees with the translation's `Controller.guard` of a body `T`: the call of the
undecorated method `B` agrees with `T` through `f` on the worlds of `P`, every successful run of
`T` from there ends in a world where the policy row agrees with the serial of the request, and
the call `Pub` of `_publish` agrees with the translation's on those worlds. -/
theorem eqOn_guardAst {α : Type} {P : World → Prop} (f : α → Val) (g : Unit → Val)
    (req : Loose Request) {B Pub : M Val} {T : M α} (hB : EqOn P B (f <$> T))
    (hT : OkInto P (PolicyAgrees (serialOf req)) T)
    (hPub : EqOn (PolicyAgrees (serialOf req)) Pub (g <$> Controller.publish (serialOf req) [])) :
    EqOn P (B >>= fun x => Pub >>= fun _ => pure x) (f <$> Controller.guard req T) := by
  unfold Controller.guard
  simp only [map_bind,map_pure]
  refine eqOn_bind_map (Q := PolicyAgrees (serialOf req)) f hB (okInto_of_eqOn f hB hT)
    fun b => ?_
  exact eqOn_bind_map (Q := fun _ => True) g hPub (fun _ _ _ _ _ _ _ => trivial)
    fun _ => eqOn_of_eq rfl

/-! ### Self-checks -/

variable [Stop] in
/-- A wrapped method that returns 1 and a `_publish` that returns `None`: `guarded` returns 1. -/
example (gens : Gens) (self : Val) (req : Loose Request) :
    run (fun f _ => if f = "op" then pure (.int 1) else pure .none) gens ["self", "req"]
      (guardAst "op" ["self", "req"]) [self, enc req] = pure (.int 1) := by
  rw [run_guardAst]
  simp

variable [Stop] in
/-- When `_publish` raises, `guarded` raises, whatever the method returned. -/
example (gens : Gens) (self : Val) (req : Loose Request) :
    run (fun f _ => if f = "op" then pure (.int 1) else raise) gens ["self", "req"]
      (guardAst "op" ["self", "req"]) [self, enc req] = raise := by
  rw [run_guardAst]
  simp

variable [Stop] in
/-- With fewer than two arguments `guarded` is outside the model (`run`); CPython raises. -/
example (meth : Methods) (gens : Gens) (self : Val) :
    run meth gens ["self", "req"] (guardAst "op" ["self", "req"]) [self] = bad := by
  simp [run]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
