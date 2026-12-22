import Python.StatusBob
import Python.Kept
set_option autoImplicit false

/-!
`status()[key]` in the dump: the call of `status()` runs as Python, and the subscript reads one
component of the tuple that represents the status dict (`statusKey`). For the keys `state`,
`outstanding` and `prefix_failed` that component is the translation's, both on a handle of Bob
(`Core_status_bob`, whose dict has `None` under the other two keys) and on a handle of Alice whose
start counter is within its cap (`Core_status_sem`). The callers below read no other key.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

@[simp] theorem statusKey_state (s : Status) : statusKey "state" (enc s) = pure (enc s.state) := by
  show statusKey "state" (.tuple [_, _, _, _, _]) = _
  simp [statusKey]

@[simp] theorem statusKey_outstanding (s : Status) :
    statusKey "outstanding" (enc s) = pure (enc s.outstanding) := by
  show statusKey "outstanding" (.tuple [_, _, _, _, _]) = _
  simp [statusKey]

@[simp] theorem statusKey_bob_state (s : Status) :
    statusKey "state" (encBob s) = pure (enc s.state) := by
  simp [statusKey, encBob]

@[simp] theorem statusKey_bob_outstanding (s : Status) :
    statusKey "outstanding" (encBob s) = pure (enc s.outstanding) := by
  simp [statusKey, encBob]

/-- The specification of `status()` that the callers take: on a handle of Alice whose start
counter is within its cap (`Core_status_sem`), and on a handle of Bob (`Core_status_bob`). -/
def StatusSpec (meth : Methods) : Prop :=
  (∀ x, EqOn (fun w => RoleIs x .alice w ∧ StartsWithinCap x w) (meth "Core.status" [enc x])
    (enc <$> Core.status x)) ∧
  (∀ x, EqOn (RoleIs x .bob) (meth "Core.status" [enc x]) (encBob <$> Core.status x))

/-- `status()[key]` of a handle, for a key whose component is `f` of the status for both roles,
on the worlds where the start counter of the handle is within its cap if the handle is Alice's.
The rest of both programs continues with that component. -/
theorem eqOn_status_key {β : Type} {P : World → Prop} {meth : Methods} (hs : StatusSpec meth)
    (x : Ref) (k : String) (f : Status → Val)
    (hka : ∀ s, statusKey k (enc s) = pure (f s)) (hkb : ∀ s, statusKey k (encBob s) = pure (f s))
    (hP : ∀ w, P w → RoleIs x .alice w → StartsWithinCap x w)
    {F : Val → M β} {G : Status → M β} (h : ∀ s, F (f s) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F)
      (Core.status x >>= G) := by
  have key : ∀ (g : Status → Val), (∀ s, statusKey k (g s) = pure (f s)) →
      ((g <$> Core.status x) >>= fun v => statusKey k v >>= F) = (Core.status x >>= G) := by
    intro g hg
    rw [bind_map_left]
    exact bind_ext fun s => by rw [hg s, pure_bind, h s]
  intro e w hw
  rcases hr : (w.handle x).role with _ | _
  · have h1 : meth "Core.status" [.obj (.ref x)] e w = (enc <$> Core.status x) e w :=
      hs.1 x e w ⟨hr, hP w hw hr⟩
    calc (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F) e w
        = ((enc <$> Core.status x) >>= fun v => statusKey k v >>= F) e w := by
          rw [bind_run, bind_run, h1]
      _ = _ := by rw [key enc hka]
  · have h1 : meth "Core.status" [.obj (.ref x)] e w = (encBob <$> Core.status x) e w :=
      hs.2 x e w hr
    calc (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F) e w
        = ((encBob <$> Core.status x) >>= fun v => statusKey k v >>= F) e w := by
          rw [bind_run, bind_run, h1]
      _ = _ := by rw [key encBob hkb]

/-- The same where the two continuations agree only on the worlds of a condition `P` that
`status()` keeps. -/
theorem eqOn_status_key_on {β : Type} {P : World → Prop} {meth : Methods} (hs : StatusSpec meth)
    (x : Ref) (k : String) (f : Status → Val)
    (hka : ∀ s, statusKey k (enc s) = pure (f s)) (hkb : ∀ s, statusKey k (encBob s) = pure (f s))
    (hP : ∀ w, P w → RoleIs x .alice w → StartsWithinCap x w) (hPs : OkInto P P (Core.status x))
    {F : Val → M β} {G : Status → M β} (h : ∀ s, EqOn P (F (f s)) (G s)) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F)
      (Core.status x >>= G) := by
  have key : ∀ (g : Status → Val), (∀ s, statusKey k (g s) = pure (f s)) →
      ((g <$> Core.status x) >>= fun v => statusKey k v >>= F) =
        (Core.status x >>= fun s => F (f s)) := by
    intro g hg
    rw [bind_map_left]
    exact bind_ext fun s => by rw [hg s, pure_bind]
  have hk : EqOn P (Core.status x >>= fun s => F (f s)) (Core.status x >>= G) :=
    eqOn_bind_map (Q := P) id (by rw [id_map]; exact eqOn_of_eq rfl) hPs h
  intro e w hw
  rcases hr : (w.handle x).role with _ | _
  · have h1 : meth "Core.status" [.obj (.ref x)] e w = (enc <$> Core.status x) e w :=
      hs.1 x e w ⟨hr, hP w hw hr⟩
    calc (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F) e w
        = ((enc <$> Core.status x) >>= fun v => statusKey k v >>= F) e w := by
          rw [bind_run, bind_run, h1]
      _ = _ := by rw [key enc hka]; exact hk e w hw
  · have h1 : meth "Core.status" [.obj (.ref x)] e w = (encBob <$> Core.status x) e w :=
      hs.2 x e w hr
    calc (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F) e w
        = ((encBob <$> Core.status x) >>= fun v => statusKey k v >>= F) e w := by
          rw [bind_run, bind_run, h1]
      _ = _ := by rw [key encBob hkb]; exact hk e w hw

/-- The same on a handle of Bob, with the specification of `status()` for Bob only. -/
theorem eqOn_status_key_bob {β : Type} {P : World → Prop} {meth : Methods}
    (hB : ∀ x, EqOn (RoleIs x .bob) (meth "Core.status" [enc x]) (encBob <$> Core.status x))
    (x : Ref) (k : String) (f : Status → Val) (hkb : ∀ s, statusKey k (encBob s) = pure (f s))
    (hP : ∀ w, P w → RoleIs x .bob w) {F : Val → M β} {G : Status → M β}
    (h : ∀ s, F (f s) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F)
      (Core.status x >>= G) := by
  intro e w hw
  have h1 : meth "Core.status" [.obj (.ref x)] e w = (encBob <$> Core.status x) e w :=
    hB x e w (hP w hw)
  calc (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey k v >>= F) e w
      = ((encBob <$> Core.status x) >>= fun v => statusKey k v >>= F) e w := by
        rw [bind_run, bind_run, h1]
    _ = _ := by
        rw [bind_map_left]
        exact congrFun (congrFun (bind_ext fun s => by rw [hkb s, pure_bind, h s]) e) w

omit [Stop] in
/-- A read of the role: the rest runs with the role of the handle in the world. -/
theorem attr_role_run {β : Type} (r : Ref) (F : Role → M β) (e : Env) (w : World) :
    (attr r Handle.role >>= F) e w = F (w.handle r).role e w := rfl

/-- `status()["state"]`. -/
theorem eqOn_status_state {β : Type} {P : World → Prop} {meth : Methods} (hs : StatusSpec meth)
    (x : Ref) (hP : ∀ w, P w → RoleIs x .alice w → StartsWithinCap x w)
    {F : Val → M β} {G : Status → M β} (h : ∀ s, F (enc s.state) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "state" v >>= F)
      (Core.status x >>= G) :=
  eqOn_status_key hs x "state" (fun s => enc s.state) statusKey_state statusKey_bob_state hP h

/-- `status()["outstanding"]`. -/
theorem eqOn_status_outstanding {β : Type} {P : World → Prop} {meth : Methods}
    (hs : StatusSpec meth) (x : Ref) (hP : ∀ w, P w → RoleIs x .alice w → StartsWithinCap x w)
    {F : Val → M β} {G : Status → M β} (h : ∀ s, F (enc s.outstanding) = G s) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "outstanding" v >>= F)
      (Core.status x >>= G) :=
  eqOn_status_key hs x "outstanding" (fun s => enc s.outstanding) statusKey_outstanding
    statusKey_bob_outstanding hP h

/-- `status()["outstanding"]`, where the rest agrees on a condition that `status()` keeps. -/
theorem eqOn_status_outstanding_on {β : Type} {P : World → Prop} {meth : Methods}
    (hs : StatusSpec meth) (x : Ref) (hP : ∀ w, P w → RoleIs x .alice w → StartsWithinCap x w)
    (hPs : OkInto P P (Core.status x)) {F : Val → M β} {G : Status → M β}
    (h : ∀ s, EqOn P (F (enc s.outstanding)) (G s)) :
    EqOn P (meth "Core.status" [.obj (.ref x)] >>= fun v => statusKey "outstanding" v >>= F)
      (Core.status x >>= G) :=
  eqOn_status_key_on hs x "outstanding" (fun s => enc s.outstanding) statusKey_outstanding
    statusKey_bob_outstanding hP hPs h

omit [Stop] in
/-- After a read of the controller memory `f w.ctl = x`, a condition on `f w.ctl` is one on `x`. -/
theorem cond_ctl {Φ : Ref → World → Prop} {P : World → Prop} (f : Control → Ref) (x : Ref)
    (hP : ∀ w, P w → Φ (f w.ctl) w) : ∀ w, P w ∧ f w.ctl = x → Φ x w := by
  intro w h
  have := hP w h.1
  rw [h.2] at this
  exact this

omit [Stop] in
theorem still_blockNames (n : Loose (List (Loose Int))) : Still (blockNames n) := by
  unfold blockNames
  split
  · exact still_ite _ (still_pure _) still_raise
  · exact still_raise

omit [Stop] in
/-- The condition of `eqOn_status_key` reads only the role and start cap of the handle and the
device part of its store. -/
theorem bySig_status_cond (x : Ref) :
    BySig (fun w => RoleIs x .alice w → StartsWithinCap x w) :=
  fun w v h => imp_congr (bySig_role x .alice w v h) (bySig_starts x w v h)

@[simp] theorem cmp_isnot_none_spot (o : Option Spot) :
    cmpSem .isNot (enc o) .none = pure o.isSome := by cases o <;> rfl

/-- `pos != status()["outstanding"]`: a position against the optional outstanding position. -/
@[simp] theorem cmp_ne_spot_opt (p : Spot) (o : Option Spot) :
    cmpSem .ne (.obj (.spot p)) (enc o) = pure (decide (o ≠ some p)) := by
  cases o with
  | none => rfl
  | some q =>
    show pure (!decide (p = q)) = _
    by_cases h : p = q <;> simp [h, eq_comm]

@[simp] theorem decM_spot_obj (s : Spot) : (decM (Val.obj (.spot s)) : M Spot) = pure s := rfl

/-- `p[0]` and `p[1]` on a pair. -/
@[simp] theorem itemAt_pair_fst {α β : Type} [Enc α] [Enc β] (p : α × β) :
    itemAt 0 (enc p) = pure (enc p.1) := rfl
@[simp] theorem itemAt_pair_snd {α β : Type} [Enc α] [Enc β] (p : α × β) :
    itemAt 1 (enc p) = pure (enc p.2) := rfl

omit [Stop] in
theorem still_side (r : Ref) (ρ : Role) : Still (Core.side r ρ) := by
  unfold Core.side
  exact still_bind (still_attr _ _) fun _ => still_ite _ still_raise (still_pure _)

omit [Stop] in
theorem still_rotationAllowed (r : Ref) : Still (Core.rotationAllowed r) := by
  unfold Core.rotationAllowed Core.transition
  exact still_bind (still_bind (still_attr _ _) fun _ => still_bind (still_attr _ _) fun _ =>
    still_pure _) fun _ => still_ite _ still_raise (still_pure _)

omit [Stop] in
theorem still_stream (r : Ref) (ρ : Role) : Still (Core.stream r ρ) := by
  unfold Core.stream Core.side
  exact still_bind (still_bind (still_attr _ _) fun _ => still_ite _ still_raise (still_pure _))
    fun _ => still_bind (still_live _) fun _ => still_pure _

/-- `!=` of a status word against the Python string literal `"open"`. -/
@[simp] theorem cmp_ne_word_open (w : Word) :
    cmpSem .ne (enc w) (.str "open") = pure (decide (w ≠ .open)) := cmp_ne_enc w .open

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
