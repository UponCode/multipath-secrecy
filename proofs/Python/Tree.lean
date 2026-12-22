import Python.Start
import Python.Step
import Python.Leaves
import Python.Status
import Python.CoreStart
import Python.StatusBob
import Python.Authorize
import Python.ControllerStart
import Python.WitnessCall
set_option autoImplicit false

/-!
The call tree of `Controller.start` as one Python program. Every call runs the body of the callee
as Python, and the value it returns flows on. The theorems at the end say that this program,
started on encoded arguments, gives the encoded result of the translation, with the same
environment and world: `endpoint_start_composed` from every world, `core_start_composed` and
`controller_start_composed` from every world in which the start counter of the handle is within
its cap.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- How a call binds its arguments, then the body of the callee. A class method gets its class,
and `random_bytes` of `Endpoint.start`, when left out, gets its default `secrets.token_bytes`.
Neither value is representable here: both are the placeholder `.obj .other`, the theorems are
proved with it, and the bodies do not read it (the class is never used, and the call of
`random_bytes` is the leaf `coin`). The decorator `_guard` of `Controller.start` is the frozen
leaf `Controller.guard` around the body. -/
def startTree (C : Crypto) (m : Methods) (g : Gens) (f : String) (vs : List Val) : M Val :=
  if f = "Endpoint.kept" then run m g ["self"] (Endpoint_keptAst C) vs
  else if f = "Endpoint.live" then run m g ["self"] (Endpoint_liveAst C) vs
  else if f = "Endpoint.spendStart" then run m g ["self"] (Endpoint_spendStartAst C) vs
  else if f = "Endpoint.takeMask" then run m g ["self","name"] (Endpoint_takeMaskAst C) vs
  else if f = "children" then run m g ["name"] (childrenAst C) vs
  else if f = "fromRaw" then run m g ["cls","raw","block","tag"] (fromRawAst C) (.obj .other :: vs)
  else if f = "wireId" then run m g ["name"] (wireIdAst C) vs
  else if f = "Endpoint.anchored" then run m g ["self"] (Endpoint_anchoredAst C) vs
  else if f = "Endpoint.writeAnchor" then run m g ["self"] (Endpoint_writeAnchorAst C) vs
  else if f = "Endpoint.start" then
    run m g ["self","name","random_bytes"] (Endpoint_startAst C)
      (if vs.length = 2 then vs ++ [.obj .other] else vs)
  else if f = "Endpoint.nextParent" then run m g ["self"] (Endpoint_nextParentAst C) vs
  else if f = "Core.side" then run m g ["self","role"] (Core_sideAst C) vs
  else if f = "Core.transition" then run m g ["self"] (Core_transitionAst C) vs
  else if f = "Core.status" then run m g ["self"] (Core_statusAst C) vs
  else if f = "Core.start" then run m g ["self"] (Core_startAst C) vs
  else if f = "identities" then run m g ["a","b","label","depth"] (identitiesAst C) vs
  else if f = "Controller.floor" then run m g ["self"] (Controller_floorAst C) vs
  else if f = "witness" then
    run m g ["path","pair","epoch","serial","marks","publish","revoke","owner","claim","expected",
      "successor","names","label"] (witnessPathAst C) vs
  else if f = "Controller.authorize" then run m g ["self","req"] (Controller_authorizeAst C) vs
  else if f = "Controller.start" then
    -- The decorator `_guard` is a frozen leaf: `Controller.guard` of the request around the body.
    match vs with
    | [_, r] => do
      let q ← (decM r : M (Loose Request))
      Controller.guard q (run m g ["self","req"] (Controller_startAst C) vs)
    | _ => bad
  else bad

/-- The generator context managers of the tree. -/
def startGens (C : Crypto) (m : Methods) (g : Gens) (f : String) (vs : List Val) (act : M Out) :
    M Out :=
  if f = "oem_pilot.Endpoint._step" then genRun m g ["self"] (Endpoint_stepAst C) vs act
  else bad

/-- The program with calls at most `n` deep; a deeper call is outside the model (`bad`). -/
def startProg (C : Crypto) : Nat → Methods × Gens
  | 0 => (fun _ _ => bad, fun _ _ _ => bad)
  | n+1 => (startTree C (startProg C n).1 (startProg C n).2,
            startGens C (startProg C n).1 (startProg C n).2)

section
variable (C : Crypto) (n : Nat)

theorem prog_kept (s : Ref) :
    (startProg C (n+1)).1 "Endpoint.kept" [enc s] = enc <$> Endpoint.kept s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_kept_sem C _ _ s

theorem prog_spendStart (s : Ref) :
    (startProg C (n+1)).1 "Endpoint.spendStart" [enc s] = enc <$> Endpoint.spendStart s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_spendStart_sem C _ _ s

theorem prog_takeMask (s : Ref) (k : Nat) :
    (startProg C (n+1)).1 "Endpoint.takeMask" [enc s, enc k] = enc <$> Endpoint.takeMask s k := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_takeMask_sem C _ _ s k

theorem prog_children (k : Nat) :
    (startProg C (n+1)).1 "children" [enc k] = enc <$> children k := by
  simp only [startProg,startTree,↓reduceIte]
  exact children_sem C _ _ k

theorem prog_fromRaw (r : Bytes) (b t : Nat) :
    (startProg C (n+1)).1 "fromRaw" [enc r, enc b, enc t] = enc <$> fromRaw r b t := by
  simp only [startProg,startTree,↓reduceIte]
  exact fromRaw_sem C _ _ _ r b t

theorem prog_wireId (k : Nat) :
    (startProg C (n+1)).1 "wireId" [enc k] = enc <$> wireId k := by
  simp only [startProg,startTree,↓reduceIte]
  exact wireId_sem C _ _ k

theorem prog_anchored (s : Ref) :
    (startProg C (n+1)).1 "Endpoint.anchored" [enc s] = enc <$> Endpoint.anchored s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_anchored_sem C _ _ s

theorem prog_writeAnchor (s : Ref) :
    (startProg C (n+1)).1 "Endpoint.writeAnchor" [enc s] = enc <$> Endpoint.writeAnchor s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_writeAnchor_sem C _ _ s

theorem prog_live (s : Ref) :
    (startProg C (n+2)).1 "Endpoint.live" [enc s] = enc <$> Endpoint.live s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_live_sem C _ _ s (prog_kept C n)

theorem prog_step (r : Ref) (act : M Out) :
    (startProg C (n+2)).2 "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act := by
  simp only [startProg,startGens,↓reduceIte]
  exact Endpoint_step_sem C _ _ r act (prog_anchored C n) (prog_writeAnchor C n)

/-- The call tree of `Endpoint.start`, run as Python with calls at least three deep allowed,
gives the encoded result of the translation from every environment and world. -/
theorem endpoint_start_composed (s : Ref) (k : Nat) :
    (startProg C (n+3)).1 "Endpoint.start" [enc s, enc k] = enc <$> Endpoint.start C s k := by
  simp only [startProg,startTree,↓reduceIte,List.length_cons,List.length_nil]
  exact Endpoint_start_sem C _ _ _ s k (prog_live C n) (prog_spendStart C (n+1))
    (prog_takeMask C (n+1)) (prog_children C (n+1)) (prog_fromRaw C (n+1)) (prog_wireId C (n+1))
    (prog_step C n)

theorem prog_side (s : Ref) (ρ : Role) :
    (startProg C (n+1)).1 "Core.side" [enc s, enc ρ] = enc <$> Core.side s ρ := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_side_sem C _ _ s ρ

theorem prog_transition (s : Ref) :
    (startProg C (n+1)).1 "Core.transition" [enc s] = enc <$> Core.transition s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_transition_sem C _ _ s

theorem prog_nextParent (s : Ref) :
    (startProg C (n+3)).1 "Endpoint.nextParent" [enc s] = enc <$> Endpoint.nextParent s := by
  simp only [startProg,startTree,↓reduceIte]
  exact Endpoint_nextParent_sem C _ _ s (prog_step C n)

/-- `status()` of a handle whose role is Alice and whose start counter is within its cap. -/
theorem prog_status (s : Ref) :
    EqOn (fun w => RoleIs s .alice w ∧ StartsWithinCap s w)
      ((startProg C (n+3)).1 "Core.status" [enc s]) (enc <$> Core.status s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_status_sem C _ _ s (prog_step C n) (prog_transition C (n+1))

/-- The call tree of `Core.start`, run as Python with calls at least four deep allowed, gives
the encoded result of the translation from every environment and from every world in which the
start counter of the handle is within its cap. -/
theorem core_start_composed (s : Ref) :
    EqOn (StartsWithinCap s) ((startProg C (n+4)).1 "Core.start" [enc s])
      (enc <$> Core.start C s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_start_sem C _ _ s (prog_side C (n+2)) (prog_live C (n+1)) (prog_status C n)
    (prog_nextParent C n) (endpoint_start_composed C n)

theorem prog_identities (a b : Ref) (l d : Nat) :
    (startProg C (n+1)).1 "identities" [enc a, enc b, enc l, enc d] = enc <$> identities a b l d := by
  simp only [startProg,startTree,↓reduceIte]
  exact identities_sem C _ _ a b l d

theorem prog_floor (v : Val) :
    (startProg C (n+1)).1 "Controller.floor" [v] = enc <$> Controller.floor := by
  simp only [startProg,startTree,↓reduceIte]
  exact Controller_floor_sem C _ _ v

theorem prog_witness (pair epoch serial : Nat) (marks : Nat × Nat) (owner s : Nat) :
    (startProg C (n+1)).1 "witness" [.obj .other, enc pair, enc epoch, enc serial, enc marks,
      .bool false, .bool false, enc (OwnerId.of owner), .bool false, .tuple [enc s], .none, .tuple [],
      .none] =
    enc <$> witness pair epoch serial marks false false owner false [s] 0 [] none := by
  simp only [startProg,startTree,↓reduceIte]
  exact witness_auth_path C _ _ pair epoch serial marks owner s

/-- `status()` of a handle whose role is Bob. -/
theorem prog_status_bob (s : Ref) :
    EqOn (RoleIs s .bob) ((startProg C (n+3)).1 "Core.status" [enc s]) (encBob <$> Core.status s) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Core_status_bob C _ _ s (prog_step C n) (prog_transition C (n+1))

theorem prog_authorize (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w)
      ((startProg C (n+4)).1 "Controller.authorize" [v, enc r]) (enc <$> Controller.authorize r) := by
  simp only [startProg,startTree,↓reduceIte]
  exact Controller_authorize_sem C _ _ v r (prog_identities C (n+2)) (prog_floor C (n+2))
    (prog_witness C (n+2)) (prog_status C n) (prog_status_bob C n)

/-- The whole call tree of `Controller.start`, run as Python with calls at least five deep
allowed, gives the encoded result of the translation from every environment and from every world
in which the start counter of the controller's first handle is within its cap. The decorator
`_guard` is a frozen leaf. -/
theorem controller_start_composed (v : Val) (r : Loose Request) :
    EqOn (fun w => StartsWithinCap w.ctl.a w) ((startProg C (n+5)).1 "Controller.start" [v, enc r])
      (enc <$> Controller.start C r) := by
  simp only [startProg,startTree,↓reduceIte,decM_enc,pure_bind]
  exact Controller_start_sem C _ _ v r (prog_authorize C n) (core_start_composed C n)

end

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
