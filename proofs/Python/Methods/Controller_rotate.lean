import Python.StatusAny
import Python.Methods.ControllerLemmas
import Python.Methods.CoreLemmas
import Python.Methods.provisionPair
set_option autoImplicit false

/-!
`Controller.rotate` as Python runs it, from every environment and every world. The body has two
nested `with Core(...)` blocks and a policy transaction, whose outcomes carry every local; the
helper lemmas cut an outcome to the locals that the rest of the body reads (`coreBlock_keep`,
`coreBlock_value`, `rotate_commit`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- A transition record (a dict) is true in a Python test. -/
theorem truthy_enc_handover (h : Handover) : (enc h : Val).truthy = true := rfl

/-- `None` is false in a Python test. -/
theorem truthy_val_none : Val.none.truthy = false := rfl

/-- A caller's argument of the expected type is written as that type. -/
theorem enc_loose_val {α : Type} [Enc α] (a : α) : (enc (Loose.val a) : Val) = enc a := rfl

/-- `None` does not read as a handoff result: its subscript raises. -/
theorem decM_none_answer : (decM .none : M Answer) = raise := rfl

attribute [local simp] truthy_enc_handover truthy_val_none enc_loose_val decM_none_answer

/-- The continuation after a `with Core(...)` block that reads one local of its outcome: the block
may be cut to that local. -/
theorem coreBlock_keep {β : Type} (r : Ref) (N : List String) (X : M Out) (K : Out → M β)
    (h : ∀ o, K (Out.keep N o) = K o) :
    (coreBlock r X >>= K) = (coreBlock r (Out.keep N <$> X) >>= K) := by
  unfold coreBlock
  rw [← map_cleanup]
  simp only [bind_assoc, bind_map_left, pure_bind, h]

/-- A `with Core(...)` block whose outcome, cut to the local `x`, is the outcome in which `x` is `d`,
followed by `return x`: the value `d` after the translation's block. -/
theorem coreBlock_value {β : Type} (r : Ref) (X : M Out) (Y : M β) (x : String) (d : Val)
    (h : Out.keep [x] <$> X = (fun _ => Out.next (fun z => if z = x then some d else none) none) <$> Y) :
    (coreBlock r X >>= fun o => Out.value <$> o.andThen fun loc' _ =>
        Out.ret <$> match loc' x with
          | some v => pure v
          | none => raise) =
      (fun _ => d) <$> coreBlock r Y := by
  rw [coreBlock_keep r [x] X _ (fun o => by
    cases o with
    | next L g => simp [Out.keep, Locals.keep]
    | ret v => rfl), h, coreBlock_map_congr r _ Y _ rfl, bind_map_left]
  simp [← bind_pure_comp]

/-- Two `with Core(...)` blocks whose bodies agree after mapping. -/
theorem coreBlock_map_eq {α β γ : Type} (r : Ref) (X : M α) (Y : M β) (f : α → γ) (g : β → γ)
    (h : f <$> X = g <$> Y) : f <$> coreBlock r X = g <$> coreBlock r Y := by
  rw [← coreBlock_map_congr r _ X f rfl, ← coreBlock_map_congr r _ Y g rfl, h]

/-- The policy transaction of `rotate` and the `_commit` after it, on both sides. Python's
transaction leaves its outcome with the locals `L updated marks pending`; the call of `_commit`
reads `self`, `depth`, `req`, `marks` and `pending` from it. The translation returns the marks
and the pending stamp. Both sides end in the outcome whose local `depth` is `d`. -/
theorem rotate_commit (meth : Methods) (self : Val) (req : Loose Request) (d : Nat)
    (hc_commit : ∀ (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat),
      meth "Controller.commit" [self, enc epoch, enc serial, enc marks, enc pending, .tuple []] =
        enc <$> Controller.commit epoch serial marks pending [])
    (now : M Nat) (upd : Nat → M Nat) (mk : M (Nat × Nat)) (ed : Nat × Nat → M Unit) (st : M Nat)
    (L : Nat → Nat × Nat → Nat → Locals)
    (h1 : ∀ u m p, L u m p "self" = some self) (h2 : ∀ u m p, L u m p "depth" = some (enc d))
    (h3 : ∀ u m p, L u m p "req" = some (enc req)) (h4 : ∀ u m p, L u m p "marks" = some (enc m))
    (h5 : ∀ u m p, L u m p "pending" = some (enc p)) :
    (transaction .policy (do
        let x ← now
        let u ← upd x
        if u = 1 then do
          let m ← mk
          ed m
          (fun p => Out.next (L u m p) none) <$> st
        else raise) >>= fun a => Out.keep ["depth"] <$> a.andThen fun loc' got' => do
          let s ← lookupM loc' "self"
          let e ← lookupM loc' "depth"
          let r ← lookupM loc' "req"
          let r ← (decM r : M (Loose Request))
          let m ← lookupM loc' "marks"
          let p ← lookupM loc' "pending"
          (fun _ => Out.next loc' got') <$>
            meth "Controller.commit" [s, e, enc (serialOf r), m, p, .tuple []]) =
    (transaction .policy (do
        let x ← now
        let u ← upd x
        if u = 1 then do
          let m ← mk
          ed m
          Prod.mk m <$> st
        else raise) >>= fun a =>
      (fun _ => Out.next (fun z => if z = "depth" then some (enc d) else none) none) <$>
        Controller.commit d (serialOf req) a.1 a.2 []) := by
  rw [transaction_keep _ ["self","depth","req","marks","pending"] _ _ (by
    intro o
    cases o with
    | next M g => simp [lookupM, Out.keep, Locals.keep]
    | ret v => rfl)]
  refine transaction_bind_congr _ _ _ (fun q => Out.next (fun z =>
    if z = "self" then some self else if z = "depth" then some (enc d) else
    if z = "req" then some (enc req) else if z = "marks" then some (enc q.1) else
    if z = "pending" then some (enc q.2) else none) none) _ _ ?_ ?_
  · simp [map_bind, Out.keep, Locals.keep, h1, h2, h3, h4, h5]
    py_close'
  · intro q
    simp [lookupM, hc_commit, Out.keep, Locals.keep]

set_option maxHeartbeats 4000000 in
/-- **`Controller.rotate` as Python runs it** (`Controller_rotateAst`) gives the encoded result of
the translation's `Controller.rotate`, for any controller object `self`, request and ticket, from every environment and every world. The
specifications of its callees are hypotheses, each from every world: `_authorize`, the generator
`_step` (`a._ep._step()`), `offer_rotation` and `take_rotation` with the placeholder anchor
`.obj .other` (the `*left` and `*right` of `_files(...)`), `status()` (`StatusAt`: only the
component `state` is read), `prepare_rotation`, `_fail`, the constructor `Core(...)` with minimum
0, `_identities`, `activate`, `resume`, `_marks`, `_stage`
and `_commit` with `names=()`. The two `with Core(...)` blocks exit by `coreBlock`. -/
theorem Controller_rotate_sem (C : Crypto) (meth : Methods) (gens : Gens) (self : Val)
    (req : Loose Request) (ticket : Loose Bytes)
    (hc_authorize : meth "Controller.authorize" [self, enc req] = enc <$> Controller.authorize req)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hc_offerRotation : ∀ (x store : Ref),
      meth "Core.offerRotation" [enc x, enc store, .obj .other, .bool false] =
        enc <$> Core.offerRotation C x store)
    (hc_status : StatusAt meth)
    (hc_prepareRotation : ∀ (x : Ref),
      meth "Core.prepareRotation" [enc x] = enc <$> Core.prepareRotation x)
    (hc_takeRotation : ∀ (x : Ref) (t : Bytes) (store : Ref),
      meth "Core.takeRotation" [enc x, enc t, enc store, .obj .other] =
        enc <$> Core.takeRotation C x t store)
    (hc_fail : ∀ (reason : Val), meth "Controller.fail" [self, reason] = (Controller.fail : M Val))
    (hc_coreOpen : ∀ (x : Ref),
      meth "Core.open" [enc x, enc x, .obj .other, enc (0 : Nat)] = enc <$> Core.open x 0)
    (hc_identities : ∀ (x y : Ref) (label depth : Nat),
      meth "identities" [enc x, enc y, enc label, enc depth] = enc <$> identities x y label depth)
    (hc_resume : ∀ (x : Ref) (session generation : Nat),
      meth "Core.resume" [enc x, enc session, enc generation] =
        enc <$> Core.resume x session generation)
    (hc_marksOf : ∀ (x y : Ref), meth "marksOf" [enc x, enc y] = enc <$> marksOf x y)
    (hc_stage : meth "Controller.stage" [self] = enc <$> Controller.stage)
    (hc_commit : ∀ (epoch serial : Nat) (marks : Nat × Nat) (pending : Nat),
      meth "Controller.commit" [self, enc epoch, enc serial, enc marks, enc pending, .tuple []] =
        enc <$> Controller.commit epoch serial marks pending [])
    (hc_activate : ∀ (x : Ref) (doc : Bytes) (old : Nat),
      meth "Core.activate" [enc x, enc doc, enc old] = enc <$> Core.activate C x doc old) :
    run meth gens ["self", "req", "ticket"] (Controller_rotateAst C) [self, enc req, enc ticket] =
      enc <$> Controller.rotate C req ticket := by
  simp only [enc_ref] at hc_offerRotation hc_prepareRotation hc_takeRotation hc_coreOpen hc_identities hc_resume hc_marksOf hc_activate
  simp only [enc_bytes] at hc_takeRotation hc_activate
  cases ticket with
  | other =>
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
      Val.truthy,Controller_rotateAst,Controller.rotate,hc_authorize,hg,step_map,bind_map_left,
      Loose.is]
    py_close'
  | val t =>
    simp [run,argsEnv,exec,execOne,evalE,evalL,evalCmp,evalOr,lookupM,bindNames,Locals.set,
      Controller_rotateAst,Controller.rotate,hc_authorize,hg,
      statusAt_state_bind hc_status,Controller.fail,withCore_eq,step_map,bind_map_left,
      hc_offerRotation,hc_prepareRotation,hc_takeRotation,hc_coreOpen,hc_identities,hc_resume,
      hc_marksOf,hc_stage,hc_fail,hc_activate,map_bind]
    py_close'
    all_goals refine coreBlock_value _ _ _ "depth" _ ?_
    all_goals simp only [map_bind]
    all_goals (apply bind_ext; intro _)
    all_goals apply coreBlock_map_eq
    all_goals simp only [map_bind, map_ite, map_raise]
    all_goals py_close'
    all_goals
      exact rotate_commit meth self req _ hc_commit _ _ _ _ _ _ (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
