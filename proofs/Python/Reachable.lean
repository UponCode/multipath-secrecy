import Python.Program
import Python.ReachBound
import Python.StartFresh
import Python.AuthorizeAny
import Python.MethodsAny
set_option autoImplicit false

/-!
# The composed theorems of the controller without a world condition

The composed theorems of `Python.Tree` and `Python.Program` for `start`, `receive`, `finish`,
`recover_prefix`, `settle` and `_select` assume that the start counter of a handle is within its
cap (`StartsWithinCap`). Here they hold without that assumption:

* `receive`, `finish`, `recover_prefix`, `settle` (both branches, for any `retire_pair`) and
  `_select` hold from every environment and every world (`controller_*_any`): they read only the
  components `state` and `outstanding` of the status dict, which Python computes as the
  translation does on every world (`StatusAt`, from `Core_status_int`), and `_authorize` discards
  the dicts (`Controller_authorize_any`). `revoke`, which the retirement branch of `settle`
  calls, holds from every world already (`controller_revoke_composed`).
* `start` (of `startProg` and of `prog`) holds on the worlds where every handle satisfies
  `CapFits` (`controller_start_fresh_composed`): `Core.start` reads the remaining starts, which
  Python computes in integers, but the body of `Endpoint._step` runs only on a handle that is fresh
  for its store, and there `CapFits` bounds the counter by the cap.
* In `startProg` the decorator `_guard` of `start` is the frozen leaf `Controller.guard`. In
  `prog` the decorator of `start`, `receive`, `finish` and `recover_prefix` runs as Python
  (`guardAst`), with the dumped `_publish` after the body (`eqOn_guardAst` of `Python.Guard`),
  on every world as well: `_publish` needs a policy row that agrees with the serial, which
  `_authorize` leaves and the bodies keep. So on `prog` these trees need calls one deeper:
  `start` and `recover_prefix` six, `receive` and `finish` seven.
* `CapFits` holds for every handle in the world after any list of commands of the translated
  controller (`history_capFits`, from `history_world_bounded`). So every one of these theorems
  holds in those worlds with no condition on the world left (`controller_*_reachable`); `settle`
  keeps its condition on the position.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-! ### The call tree of `Controller.start` (`startProg` of `Python.Tree`) -/

section
variable (C : Crypto) (n : Nat)

/-- `status()` on `startProg` of a handle of Alice that is opened and satisfies `CapFits`. -/
theorem tree_status_fresh (s : Ref) :
    EqOn (fun w => RoleIs s .alice w ∧ (w.handle s).identity ≠ 0 ∧ CapFits s w)
      ((startProg C (n+3)).1 "Core.status" [enc s]) (enc <$> Core.status s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_status_fresh C _ _ s (prog_step C n) (prog_transition C (n+1))

/-- `status()` on `startProg` of a handle of Alice, on every world, as `encAt` of the counter and
the cap of the world. -/
theorem tree_status_int (s : Ref) (x0 y0 : Nat) :
    EqOn (fun w => RoleIs s .alice w ∧ CountsAre s x0 y0 w)
      ((startProg C (n+3)).1 "Core.status" [enc s]) (encAt x0 y0 <$> Core.status s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_status_int C _ _ s (prog_step C n) (prog_transition C (n+1)) x0 y0

/-- `status()` on `startProg` satisfies `StatusAt`. -/
theorem tree_statusAt : StatusAt (startProg C (n+3)).1 :=
  statusAt_of (fun x x0 y0 => tree_status_int C n x x0 y0) (prog_status_bob C n)

/-- `_authorize` on `startProg`, run as Python with calls at least four deep allowed, is the
translation's, from every environment and every world. -/
theorem tree_authorize_any (v : Val) (r : Loose Request) :
    (startProg C (n+4)).1 "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r := by
  simp only [startProg,startTree,↓reduceIte]
  exact M.ext fun e w => Controller_authorize_any C _ _ v r (prog_identities C (n+2))
    (prog_floor C (n+2)) (prog_witness C (n+2)) (tree_statusAt C n) e w trivial

/-- The call tree of `Core.start` on `startProg`, run as Python with calls at least four deep
allowed, gives the encoded result of the translation from every environment and from every world
in which the handle is opened and satisfies `CapFits`. -/
theorem tree_core_start_fresh (s : Ref) :
    EqOn (fun w => (w.handle s).identity ≠ 0 ∧ CapFits s w)
      ((startProg C (n+4)).1 "Core.start" [enc s]) (enc <$> Core.start C s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_start_fresh C _ _ s (prog_side C (n+2)) (prog_live C (n+1)) (tree_status_fresh C n)
    (prog_nextParent C n) (endpoint_start_composed C n)

/-- The whole call tree of `Controller.start` (`startProg`), run as Python with calls at least
five deep allowed, gives the encoded result of the translation from every environment and from
every world in which every handle satisfies `CapFits`. The decorator `_guard` is a frozen leaf. -/
theorem controller_start_fresh_composed (v : Val) (r : Loose Request) :
    EqOn (fun w => ∀ q, CapFits q w) ((startProg C (n+5)).1 "Controller.start" [v, enc r])
      (enc <$> Controller.start C r) := by
  simp only [startProg,startTree,↓reduceIte,decM_enc,pure_bind]
  exact Controller_start_fresh C _ _ v r (tree_authorize_any C n) (tree_core_start_fresh C n)

end

/-- For any provisioning parameters, any environment `e0` of provisioning, any list `cs` of
commands with their environments (samples, tokens, faults, caller behaviour, restarts), any
receiver value `v`, any request `r` and any environment `e`: in the world that the translated
controller reaches after `cs`,
the call tree of `Controller.start` (`startProg`) run as Python with calls at least five deep
allowed gives the encoded result of the translation, with the same environment and world. The
decorator `_guard` is a frozen leaf. No condition on the world is left. -/
theorem controller_start_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (r : Loose Request) (e : Env) :
    (startProg C (n+5)).1 "Controller.start" [v, enc r] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (enc <$> Controller.start C r) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world :=
  controller_start_fresh_composed C n v r e _
    (history_capFits C client purpose label limit starts sessions e0 cs)

namespace Program

/-! ### The whole program (`prog` of `Python.Program`) -/

section
variable (C : Crypto) (n : Nat)

/-- `status()` of a handle of Alice that is opened and satisfies `CapFits`. -/
theorem prog_status_fresh (s : Ref) :
    EqOn (fun w => RoleIs s .alice w ∧ (w.handle s).identity ≠ 0 ∧ CapFits s w)
      ((prog C (n+3)).1 "Core.status" [enc s]) (enc <$> Core.status s) := by
  rw [prog_fst,progTree_status]
  exact Core_status_fresh C _ _ s (prog_step C n) (prog_transition C (n+1))

/-- `status()` of a handle of Alice, on every world, as `encAt` of the counter and the cap of the
world. -/
theorem prog_status_int (s : Ref) (x0 y0 : Nat) :
    EqOn (fun w => RoleIs s .alice w ∧ CountsAre s x0 y0 w)
      ((prog C (n+3)).1 "Core.status" [enc s]) (encAt x0 y0 <$> Core.status s) := by
  rw [prog_fst,progTree_status]
  exact Core_status_int C _ _ s (prog_step C n) (prog_transition C (n+1)) x0 y0

/-- `status()` on this table satisfies `StatusAt`. -/
theorem prog_statusAt : StatusAt (prog C (n+3)).1 :=
  statusAt_of (fun x x0 y0 => prog_status_int C n x x0 y0) (prog_status_bob C n)

/-- `_authorize`, from every environment and every world. -/
theorem prog_authorize_any (v : Val) (r : Loose Request) :
    (prog C (n+4)).1 "Controller.authorize" [v, enc r] = enc <$> Controller.authorize r := by
  rw [prog_fst,progTree_authorize]
  exact M.ext fun e w => Controller_authorize_any C _ _ v r (prog_identities C (n+2))
    (prog_floor C (n+2)) (prog_witness_auth C (n+2)) (prog_statusAt C n) e w trivial

/-- The call tree of `Core.start`, from every environment and from every world in which the
handle is opened and satisfies `CapFits`. -/
theorem core_start_fresh_composed (s : Ref) :
    EqOn (fun w => (w.handle s).identity ≠ 0 ∧ CapFits s w)
      ((prog C (n+4)).1 "Core.start" [enc s]) (enc <$> Core.start C s) := by
  rw [prog_fst,progTree_coreStart]
  exact Core_start_fresh C _ _ s (prog_side C (n+2)) (prog_live C (n+1)) (prog_status_fresh C n)
    (prog_nextParent C n) (endpoint_start_composed C n)

/-- `Core.settle`, from every environment and every world. -/
theorem prog_coreSettle_any (s : Ref) (fence : Spot) :
    (prog C (n+4)).1 "Core.settle" [enc s, enc fence] = enc <$> Core.settle s fence := by
  rw [prog_fst,progTree_coreSettle]
  exact M.ext fun e w => Core_settle_any C _ _ s fence (prog_stream C n) (prog_statusAt C n)
    (prog_step C (n+1)) e w trivial

/-- The call tree of `Controller._select`, from every environment and every world. Python's
`_select` returns `None`; the translation returns the checked names. -/
theorem controller_select_any (v : Val) (names : Loose (List (Loose Int))) :
    (prog C (n+4)).1 "Controller.select" [v, enc names] =
      (fun _ => Val.none) <$> Controller.select names := by
  rw [prog_fst,progTree_select]
  exact M.ext fun e w => Controller_select_any C _ _ v names (prog_statusAt C n)
    (prog_step C (n+1)) e w trivial

/-- The undecorated `Controller.start`, from every environment and from every world in which
every handle satisfies `CapFits`. -/
theorem prog_startWrapped_fresh (v : Val) (r : Loose Request) :
    EqOn (fun w => ∀ q, CapFits q w)
      ((prog C (n+5)).1 "Controller.start.__wrapped__" [v, enc r]) (enc <$> startBody C r) := by
  rw [prog_fst,progTree_startWrapped]
  exact Controller_start_fresh_body C _ _ v r (prog_authorize_any C n)
    (core_start_fresh_composed C n)

/-- The whole call tree of `Controller.start`, from every environment and from every world in
which every handle satisfies `CapFits`. The decorator `_guard` runs as Python (`guardAst`), with
the dumped `_publish` after the body (`eqOn_guardAst`, `okInto_startBody`). -/
theorem controller_start_fresh_composed (v : Val) (r : Loose Request) :
    EqOn (fun w => ∀ q, CapFits q w) ((prog C (n+6)).1 "Controller.start" [v, enc r])
      (enc <$> Controller.start C r) := by
  rw [prog_fst,progTree_controllerStart,run_guardAst,start_guard]
  exact eqOn_guardAst enc enc r (prog_startWrapped_fresh C n v r) (okInto_startBody C r)
    (prog_publish C (n+2) v (serialOf r))

/-- The undecorated `Controller.recover_prefix`, from every environment and every world. -/
theorem prog_recoverPrefixWrapped_any (v : Val) (r : Loose Request) :
    EqOn (fun _ => True) ((prog C (n+5)).1 "Controller.recoverPrefix.__wrapped__" [v, enc r])
      (enc <$> recoverPrefixBody r) := by
  rw [prog_fst,progTree_recoverPrefixWrapped]
  exact Controller_recoverPrefix_any C _ _ v r (prog_authorize_any C n) (prog_statusAt C (n+1))
    (prog_step C (n+2))

/-- The whole call tree of `Controller.recover_prefix`, from every environment and every world.
The decorator `_guard` runs as Python, with the dumped `_publish` after the body
(`eqOn_guardAst`, `okInto_recoverPrefixBody`). -/
theorem controller_recoverPrefix_any (v : Val) (r : Loose Request) :
    (prog C (n+6)).1 "Controller.recoverPrefix" [v, enc r] = enc <$> Controller.recoverPrefix r := by
  rw [prog_fst,progTree_recoverPrefix,run_guardAst,recoverPrefix_guard]
  exact M.ext fun e w => eqOn_guardAst enc enc r (prog_recoverPrefixWrapped_any C n v r)
    (okInto_recoverPrefixBody r) (prog_publish C (n+2) v (serialOf r)) e w trivial

/-- The whole call tree of `Controller.settle`, both branches, from every environment and every
world, for any `retire_pair` and a Python value `position` that decodes to the position `pos`
(`hpos`). With `retire_pair=True` and an outstanding name below 12, Python calls
`Controller.revoke`, run as Python (`controller_revoke_composed`), and returns the string
`'retired'` where the translation returns `true`; after an application settlement it returns
`None` where the translation returns `false` (`settleVal`). -/
theorem controller_settle_any (v : Val) (r : Loose Request) (position : Val)
    (pos : Loose Position) (hpos : (Dec.dec position : Option (Loose Position)) = some pos)
    (retire_pair : Loose Bool) :
    (prog C (n+6)).1 "Controller.settle" [v, enc r, position, enc retire_pair] =
      settleVal <$> Controller.settle r pos retire_pair := by
  rw [prog_fst,progTree_controllerSettle]
  exact M.ext fun e w => Controller_settle_any C _ _ v r position pos hpos retire_pair
    (prog_authorize_any C (n+1)) (controller_revoke_composed C (n+3) v) (prog_statusAt C (n+2))
    (prog_fence C n) (prog_coreSettle_any C (n+1)) (prog_publish C (n+2) v) e w trivial

/-- The undecorated `Controller.receive`, from every environment and every world. -/
theorem prog_receiveWrapped_any (v : Val) (r : Loose Request)
    (frames : Loose (List (Loose Bytes))) :
    EqOn (fun _ => True) ((prog C (n+6)).1 "Controller.receive.__wrapped__" [v, enc r, enc frames])
      (enc <$> receiveBody C r frames) := by
  rw [prog_fst,progTree_receiveWrapped]
  exact Controller_receive_any C _ _ v r frames (prog_authorize_any C (n+1))
    (prog_statusAt C (n+2)) (prog_coreReceive C n)

/-- The whole call tree of `Controller.receive`, from every environment and every world. The
decorator `_guard` runs as Python, with the dumped `_publish` after the body (`eqOn_guardAst`,
`okInto_receiveBody`). -/
theorem controller_receive_any (v : Val) (r : Loose Request)
    (frames : Loose (List (Loose Bytes))) :
    (prog C (n+7)).1 "Controller.receive" [v, enc r, enc frames] =
      enc <$> Controller.receive C r frames := by
  rw [prog_fst,progTree_controllerReceive,run_guardAst3 _ _ _ "frames" (by decide) (by decide),
    receive_guard]
  exact M.ext fun e w => eqOn_guardAst enc enc r (prog_receiveWrapped_any C n v r frames)
    (okInto_receiveBody C r frames) (prog_publish C (n+3) v (serialOf r)) e w trivial

/-- The undecorated `Controller.finish`, from every environment and every world. -/
theorem prog_finishWrapped_any (v : Val) (r : Loose Request) (ack : Loose Bytes) :
    EqOn (fun _ => True) ((prog C (n+6)).1 "Controller.finish.__wrapped__" [v, enc r, enc ack])
      (enc <$> finishBody r ack) := by
  rw [prog_fst,progTree_finishWrapped]
  exact Controller_finish_any C _ _ v r ack (prog_authorize_any C (n+1)) (prog_coreFinish C n)

/-- The whole call tree of `Controller.finish`, from every environment and every world. The
decorator `_guard` runs as Python, with the dumped `_publish` after the body (`eqOn_guardAst`,
`okInto_finishBody`). -/
theorem controller_finish_any (v : Val) (r : Loose Request) (ack : Loose Bytes) :
    (prog C (n+7)).1 "Controller.finish" [v, enc r, enc ack] = enc <$> Controller.finish r ack := by
  rw [prog_fst,progTree_controllerFinish,run_guardAst3 _ _ _ "ack" (by decide) (by decide),
    finish_guard]
  exact M.ext fun e w => eqOn_guardAst enc enc r (prog_finishWrapped_any C n v r ack)
    (okInto_finishBody r ack) (prog_publish C (n+3) v (serialOf r)) e w trivial

end

/-! ### In every world of every history of the translated controller

`W` below is `((provisioned client purpose label limit starts sessions e0).history C cs).1.world`:
the files and the process memory after the list `cs` of commands with their environments, for
any provisioning parameters and any environment `e0` of provisioning. These are the worlds that
the translated controller (`Process.history`) reaches; `Python.PyHistory` shows that the Python
model reaches the same worlds over the commands it covers. -/

/-- In the world after any list of commands of the translated controller, the whole call tree of
`Controller.start` (`prog`, with the decorator `_guard` and its `_publish` run as Python), run as
Python with calls at least six deep allowed, gives the encoded result of the translation from
every environment. No condition on the world is left. -/
theorem controller_start_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (r : Loose Request) (e : Env) :
    (prog C (n+6)).1 "Controller.start" [v, enc r] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (enc <$> Controller.start C r) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world :=
  controller_start_fresh_composed C n v r e _
    (history_capFits C client purpose label limit starts sessions e0 cs)

/-- In the world after any list of commands of the translated controller, the whole call tree of
`Controller.receive` (with the decorator `_guard` and its `_publish` run as Python), run as Python
with calls at least seven deep allowed, gives the encoded result of the translation from every
environment. No condition on the world is left. -/
theorem controller_receive_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (r : Loose Request)
    (frames : Loose (List (Loose Bytes))) (e : Env) :
    (prog C (n+7)).1 "Controller.receive" [v, enc r, enc frames] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (enc <$> Controller.receive C r frames) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world := by
  rw [controller_receive_any]

/-- In the world after any list of commands of the translated controller, the whole call tree of
`Controller.finish` (with the decorator `_guard` and its `_publish` run as Python), run as Python
with calls at least seven deep allowed, gives the encoded result of the translation from every
environment. No condition on the world is left. -/
theorem controller_finish_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (r : Loose Request)
    (ack : Loose Bytes) (e : Env) :
    (prog C (n+7)).1 "Controller.finish" [v, enc r, enc ack] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (enc <$> Controller.finish r ack) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world := by
  rw [controller_finish_any]

/-- In the world after any list of commands of the translated controller, the whole call tree of
`Controller.recover_prefix` (with the decorator `_guard` and its `_publish` run as Python), run as
Python with calls at least six deep allowed, gives the encoded result of the translation from
every environment. No condition on the world is left. -/
theorem controller_recoverPrefix_reachable (C : Crypto)
    (client purpose label limit starts sessions : Nat) (e0 : Env) (cs : List (Command × Env))
    (n : Nat) (v : Val) (r : Loose Request) (e : Env) :
    (prog C (n+6)).1 "Controller.recoverPrefix" [v, enc r] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (enc <$> Controller.recoverPrefix r) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world := by
  rw [controller_recoverPrefix_any]

/-- In the world after any list of commands of the translated controller, the whole call tree of
`Controller.settle` (both branches; the retirement branch calls `revoke`, run as Python), run as
Python with calls at least six deep allowed, gives `settleVal` of the translation's result from
every environment, for any `retire_pair` and a Python value `position` that decodes to the
position `pos` (`hpos`). That is a condition on the arguments; no condition on the world is
left. -/
theorem controller_settle_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (r : Loose Request) (position : Val)
    (pos : Loose Position) (hpos : (Dec.dec position : Option (Loose Position)) = some pos)
    (retire_pair : Loose Bool) (e : Env) :
    (prog C (n+6)).1 "Controller.settle" [v, enc r, position, enc retire_pair] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      (settleVal <$> Controller.settle r pos retire_pair) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world := by
  rw [controller_settle_any C n v r position pos hpos retire_pair]

/-- In the world after any list of commands of the translated controller, the call tree of
`Controller._select`, run as Python with calls at least four deep allowed, agrees with the
translation in every effect and outcome from every environment; Python returns `None` where the
translation returns the checked names. No condition on the world is left. -/
theorem controller_select_reachable (C : Crypto) (client purpose label limit starts sessions : Nat)
    (e0 : Env) (cs : List (Command × Env)) (n : Nat) (v : Val) (names : Loose (List (Loose Int)))
    (e : Env) :
    (prog C (n+4)).1 "Controller.select" [v, enc names] e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world =
      ((fun _ => Val.none) <$> Controller.select names) e
        ((provisioned client purpose label limit starts sessions e0).history C cs).1.world := by
  rw [controller_select_any]

end Program

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
