import Python.Keep
set_option autoImplicit false

/-!
Agreement on a set of worlds. Some translations are exact only on worlds that satisfy a store
invariant: for example Python subtracts integers where the translation subtracts naturals. Such a
theorem says that the two programs give the same outcome, environment and world from every
starting point whose world satisfies the invariant.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py


variable [Stop] in
@[simp] theorem cmp_is_none_natv (n : Nat) : cmpSem .is_ (enc n) .none = pure false := by
  simp [enc,encNat,cmpSem,eqSem]
variable [Stop] in
@[simp] theorem cmp_isnot_none_natv (n : Nat) : cmpSem .isNot (enc n) .none = pure true := by
  simp [enc,encNat,cmpSem,eqSem]

theorem enc_status (s : Status) : enc s = .tuple [enc s.state, enc s.outstanding, enc s.startsLeft,
    enc s.answersLeft, enc s.prefixFailed] := rfl

@[simp] theorem enc_spot (s : Spot) : enc s = Val.obj (.spot s) := rfl
variable [Stop] in
@[simp] theorem decM_none_spot : (decM Val.none : M (Option Spot)) = pure none := rfl
variable [Stop] in
@[simp] theorem decM_some_spot (s : Spot) :
    (decM (Val.obj (.spot s)) : M (Option Spot)) = pure (some s) := rfl
variable [Stop] in
@[simp] theorem decM_enc_spot_some (s : Spot) :
    (decM (enc s) : M (Option Spot)) = pure (some s) := rfl

/-- Two programs agree from every environment and every world that satisfies `P`. -/
def EqOn {α : Type} (P : World → Prop) (m₁ m₂ : M α) : Prop := ∀ e w, P w → m₁ e w = m₂ e w

/-- A program that leaves the world as it found it, whatever its outcome. -/
def Still {α : Type} (m : M α) : Prop := ∀ e w, (m e w).2.2 = w

theorem bind_run {α β : Type} (m : M α) (f : α → M β) (e : Env) (w : World) :
    (m >>= f) e w = (match m e w with
      | (.ok a,e,w) => f a e w
      | (.raised,e,w) => (.raised,e,w)
      | (.died,e,w) => (.died,e,w)) := rfl

theorem eqOn_of_eq {α : Type} {P : World → Prop} {m₁ m₂ : M α} (h : m₁ = m₂) : EqOn P m₁ m₂ :=
  fun _ _ _ => h ▸ rfl

theorem eqOn_bind_left {α β : Type} {P : World → Prop} {m₁ m₂ : M α} (f : α → M β)
    (h : EqOn P m₁ m₂) : EqOn P (m₁ >>= f) (m₂ >>= f) := by
  intro e w hw
  rw [bind_run,bind_run,h e w hw]

theorem eqOn_bind_right {α β : Type} {P : World → Prop} {m : M α} {f g : α → M β}
    (hm : Still m) (h : ∀ a, EqOn P (f a) (g a)) : EqOn P (m >>= f) (m >>= g) := by
  intro e w hw
  rw [bind_run,bind_run]
  have hs := hm e w
  rcases hr : m e w with ⟨r,e',w'⟩
  rw [hr] at hs
  simp only at hs
  subst hs
  cases r with
  | ok a => exact h a e' w' hw
  | raised => rfl
  | died => rfl

theorem eqOn_ite {α : Type} {P : World → Prop} (c : Prop) [Decidable c] {a a' b b' : M α}
    (h₁ : EqOn P a a') (h₂ : EqOn P b b') :
    EqOn P (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc]; exact h₁
  · simp only [hc]; exact h₂

theorem eqOn_transaction {α : Type} {P : World → Prop} (p : Part) {b₁ b₂ : M α}
    (h : EqOn P b₁ b₂) : EqOn P (transaction p b₁) (transaction p b₂) := by
  intro e w hw
  have h' : ∀ e, b₁ e w = b₂ e w := fun e => h e w hw
  unfold transaction
  simp only [h']

theorem still_pure {α : Type} (a : α) : Still (pure a : M α) := fun _ _ => rfl
theorem still_raise {α : Type} : Still (raise : M α) := fun _ _ => rfl

theorem still_bind {α β : Type} {m : M α} {f : α → M β} (hm : Still m) (hf : ∀ a, Still (f a)) :
    Still (m >>= f) := by
  intro e w
  rw [bind_run]
  have hs := hm e w
  rcases hr : m e w with ⟨r,e',w'⟩
  rw [hr] at hs
  simp only at hs
  subst hs
  cases r with
  | ok a => exact hf a e' w'
  | raised => rfl
  | died => rfl

theorem still_ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : Still a) (hb : Still b) :
    Still (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem still_access {α : Type} (f : World → Option (α × World))
    (hf : ∀ w a v, f w = some (a,v) → v = w) : Still (access f) := by
  intro e w
  unfold access
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only
  rcases h : f w with _ | ⟨a,v⟩
  · rfl
  · exact hf w a v h

theorem still_find {α : Type} (f : World → Option α) : Still (find f) := by
  apply still_access
  intro w a v h
  cases hf : f w <;> simp [hf] at h
  exact h.2.symm

theorem still_look {α : Type} (f : World → α) : Still (look f) :=
  still_access _ fun _ _ _ h => by cases h; rfl

theorem still_attr {α : Type} (r : Ref) (f : Handle → α) : Still (attr r f) := fun _ _ => rfl

theorem still_row (r : Ref) : Still (Sql.row r) := still_find _

theorem still_ask {α : Type} (r : Ref) (f : Device → α) : Still (Sql.ask r f) :=
  still_bind (still_row r) fun _ => still_pure _

theorem still_map {α β : Type} (f : α → β) {m : M α} (hm : Still m) : Still (f <$> m) := by
  rw [← bind_pure_comp]
  exact still_bind hm fun _ => still_pure _

theorem still_generation (r : Ref) : Still (Sql.generation r) :=
  still_bind (still_row r) fun _ => still_pure _
theorem still_mark (r : Ref) : Still (Sql.mark r) := still_bind (still_row r) fun _ => still_pure _
theorem still_anchored (r : Ref) : Still (Endpoint.anchored r) := still_find _

/-- `Endpoint.step` reads before it runs its body, so agreement of bodies carries over. -/
theorem eqOn_step {α : Type} {P : World → Prop} (r : Ref) {b₁ b₂ : M α} (h : EqOn P b₁ b₂) :
    EqOn P (Endpoint.step r b₁) (Endpoint.step r b₂) := by
  unfold Endpoint.step
  refine eqOn_bind_left _ (eqOn_transaction _ ?_)
  refine eqOn_bind_right (still_generation r) fun _ => ?_
  refine eqOn_bind_right (still_attr _ _) fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_bind_right (still_mark r) fun _ => ?_
  refine eqOn_bind_right (still_attr _ _) fun _ => ?_
  refine eqOn_bind_right (still_ite _ (still_pure _)
    (still_bind (still_anchored r) fun _ => still_bind (still_attr _ _) fun _ => still_pure _)) fun _ => ?_
  refine eqOn_ite _ (eqOn_of_eq rfl) ?_
  refine eqOn_bind_right (still_row r) fun _ => ?_
  exact eqOn_bind_left _ h

theorem eqOn_step_bind_congr {α β γ : Type} {P : World → Prop} (r : Ref) (x : M α) (y : M β)
    (g : β → α) (k : α → M γ) (k' : β → M γ) (h : EqOn P x (g <$> y)) (hk : ∀ b, k (g b) = k' b) :
    EqOn P (Endpoint.step r x >>= k) (Endpoint.step r y >>= k') := by
  have e : (Endpoint.step r y >>= k') = (Endpoint.step r (g <$> y) >>= k) := by
    rw [step_map,bind_map_left]
    exact congrArg _ (funext fun b => (hk b).symm)
  rw [e]
  exact eqOn_bind_left _ (eqOn_step r h)

/-- The start counter of the device store of `r` has not passed the start cap of its handle.
Python checks this when it opens the store and keeps it when it spends a start. -/
def StartsWithinCap (r : Ref) (w : World) : Prop :=
  ∀ s, w.store r = some s → s.dev.starts ≤ (w.handle r).startCap

/-- Where the code reads the start counter and then the cap, the invariant bounds the two
values, so the rest of both programs may use it. -/
theorem eqOn_starts {β : Type} {P : World → Prop} (r : Ref) (hP : ∀ w, P w → StartsWithinCap r w)
    (F G : Nat → Nat → M β) (h : ∀ x y, x ≤ y → F x y = G x y) :
    EqOn P
      (Sql.ask r Device.starts >>= fun x => attr r Handle.startCap >>= fun y => F x y)
      (Sql.ask r Device.starts >>= fun x => attr r Handle.startCap >>= fun y => G x y) := by
  intro e w hw
  simp only [Sql.ask,bind_assoc,pure_bind]
  rw [bind_run,bind_run]
  unfold Sql.row find access
  rcases e.fault with ⟨k,e'⟩
  cases k <;> simp only
  rcases hs : w.store r with _ | s
  · rfl
  · simp only [Option.map]
    rw [bind_run,bind_run]
    show F s.dev.starts (w.handle r).startCap e' w = G s.dev.starts (w.handle r).startCap e' w
    rw [h _ _ (hP w hw s hs)]

/-- On every successful run from a world in `P`, the final world is in `Q`. -/
def OkInto {α : Type} (P Q : World → Prop) (m : M α) : Prop :=
  ∀ e w a e' w', P w → m e w = (.ok a,e',w') → Q w'

theorem okInto_of_still {α : Type} {P : World → Prop} {m : M α} (hm : Still m) : OkInto P P m := by
  intro e w a e' w' hw hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  exact hs ▸ hw

theorem okInto_bind {α β : Type} {P : World → Prop} {m : M α} {f : α → M β}
    (hm : OkInto P P m) (hf : ∀ a, OkInto P P (f a)) : OkInto P P (m >>= f) := by
  intro e w b e' w' hw hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => exact hf a e₁ w₁ b e' w' (hm e w a e₁ w₁ hw h) hr
  | raised => cases hr
  | died => cases hr

theorem okInto_ite {α : Type} {P : World → Prop} (c : Prop) [Decidable c] {a b : M α}
    (ha : OkInto P P a) (hb : OkInto P P b) : OkInto P P (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem okInto_transaction {α : Type} {P : World → Prop} (p : Part) {b : M α}
    (hb : OkInto P P b) : OkInto P P (transaction p b) := by
  intro e w a e' w' hw hr
  unfold transaction at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : b e₁ w with ⟨r,e₂,w₂⟩
  rw [h] at hr
  cases r <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases hf2 : e₂.fault with ⟨k2,e₃⟩
  rw [hf2] at hr
  cases k2 <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hb e₁ w _ e₂ w₂ hw h

/-- The role of a handle. -/
def RoleIs (r : Ref) (ρ : Role) (w : World) : Prop := (w.handle r).role = ρ

theorem okInto_exec {α : Type} (r q : Ref) (ρ : Role) (f : Store → Option (α × Store)) :
    OkInto (RoleIs r ρ) (RoleIs r ρ) (Sql.exec q f) := by
  intro e w a e' w' hw hr
  unfold Sql.exec access at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hs : w.store q with _ | s <;> simp only [hs,reduceCtorEq,Prod.mk.injEq,false_and] at hr
  rcases hg : f s with _ | ⟨b,t⟩ <;> simp only [hg,Option.map,Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hw

theorem okInto_setAttr (r q : Ref) (ρ : Role) (f : Handle → Handle) (hf : ∀ h, (f h).role = h.role) :
    OkInto (RoleIs r ρ) (RoleIs r ρ) (setAttr q f) := by
  intro e w a e' w' hw hr
  simp only [setAttr,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  unfold RoleIs at *
  simp only [put]
  by_cases h : r = q
  · subst h; simp [hf,hw]
  · simp [h,hw]

theorem okInto_publishMark (r q : Ref) (ρ : Role) :
    OkInto (RoleIs r ρ) (RoleIs r ρ) (publishMark q) := by
  intro e w a e' w' hw hr
  unfold publishMark replace at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hw

theorem still_choice : Still choice := fun _ _ => rfl

theorem still_changed (r : Ref) (s : Store) : Still (Sql.changed r s) :=
  still_bind (still_row r) fun _ => still_ite _ still_choice (still_pure _)

/-- A step whose body only reads keeps the role of every handle. -/
theorem okInto_step_role {α : Type} (r q : Ref) (ρ : Role) {X : M α} (hX : Still X) :
    OkInto (RoleIs r ρ) (RoleIs r ρ) (Endpoint.step q X) := by
  unfold Endpoint.step Endpoint.writeAnchor Sql.setMark
  refine okInto_bind (okInto_transaction _ ?_) fun c => ?_
  · refine okInto_bind (okInto_of_still (still_generation q)) fun _ => ?_
    refine okInto_bind (okInto_of_still (still_attr _ _)) fun _ => ?_
    refine okInto_ite _ (okInto_of_still still_raise) ?_
    refine okInto_bind (okInto_of_still (still_mark q)) fun _ => ?_
    refine okInto_bind (okInto_of_still (still_attr _ _)) fun _ => ?_
    refine okInto_bind (okInto_of_still (still_ite _ (still_pure _)
      (still_bind (still_anchored q) fun _ => still_bind (still_attr _ _) fun _ => still_pure _))) fun _ => ?_
    refine okInto_ite _ (okInto_of_still still_raise) ?_
    refine okInto_bind (okInto_of_still (still_row q)) fun _ => ?_
    refine okInto_bind (okInto_of_still hX) fun _ => ?_
    refine okInto_bind (okInto_of_still (still_changed q _)) fun _ => ?_
    refine okInto_bind (okInto_ite _ ?_ (okInto_of_still (still_pure _))) fun _ => okInto_of_still (still_pure _)
    exact okInto_bind (okInto_of_still (still_attr _ _)) fun _ =>
      okInto_bind (okInto_exec r q ρ _) fun _ => okInto_of_still (still_pure _)
  · obtain ⟨c,o⟩ := c
    refine okInto_bind (okInto_ite _ ?_ (okInto_of_still (still_pure _))) fun _ => okInto_of_still (still_pure _)
    exact okInto_bind (okInto_setAttr r q ρ _ fun _ => rfl) fun _ =>
      okInto_bind (okInto_bind (okInto_publishMark r q ρ) fun _ => okInto_of_still (still_pure _))
        fun _ => okInto_of_still (still_pure _)

/-- The first program returns `g` of what the second returns, and the continuations agree on
the worlds that the first program can reach. -/
theorem eqOn_bind_map {α β γ : Type} {P Q : World → Prop} {m₁ : M α} {m₂ : M β} (g : β → α)
    {k : α → M γ} {k' : β → M γ} (h : EqOn P m₁ (g <$> m₂)) (hq : OkInto P Q m₁)
    (hk : ∀ b, EqOn Q (k (g b)) (k' b)) : EqOn P (m₁ >>= k) (m₂ >>= k') := by
  intro e w hw
  have h1 := h e w hw
  rw [map_run] at h1
  rw [bind_run,bind_run,h1]
  rcases hr : m₂ e w with ⟨r,e',w'⟩
  cases r with
  | ok b =>
    have : m₁ e w = (.ok (g b),e',w') := by rw [h1,hr]
    exact hk b e' w' (hq e w _ e' w' hw this)
  | raised => rfl
  | died => rfl

theorem okInto_weaken {α : Type} {P P' Q : World → Prop} {m : M α} (hP : ∀ w, P w → P' w)
    (h : OkInto P' Q m) : OkInto P Q m := fun e w a e' w' hw hr => h e w a e' w' (hP w hw) hr

theorem eqOn_weaken {α : Type} {P P' : World → Prop} {m₁ m₂ : M α} (hP : ∀ w, P w → P' w)
    (h : EqOn P' m₁ m₂) : EqOn P m₁ m₂ := fun e w hw => h e w (hP w hw)

/-- Under `RoleIs`, reading the role gives that role. -/
theorem eqOn_role {β : Type} {P : World → Prop} (r : Ref) (ρ : Role) (hP : ∀ w, P w → RoleIs r ρ w)
    {F G : Role → M β} (h : EqOn P (F ρ) (G ρ)) :
    EqOn P (attr r Handle.role >>= F) (attr r Handle.role >>= G) := by
  intro e w hw
  rw [bind_run,bind_run]
  show F (w.handle r).role e w = G (w.handle r).role e w
  rw [hP w hw]
  exact h e w hw

theorem eqOn_role_left {β : Type} {P : World → Prop} (r : Ref) (ρ : Role) (hP : ∀ w, P w → RoleIs r ρ w)
    {F : Role → M β} {G : M β} (h : EqOn P (F ρ) G) : EqOn P (attr r Handle.role >>= F) G := by
  intro e w hw
  rw [bind_run]
  show F (w.handle r).role e w = G e w
  rw [hP w hw]
  exact h e w hw

variable [Stop] in
theorem still_bad {α : Type} : Still (bad : M α) := fun _ _ => rfl

variable [Stop] in
theorem still_decM {α : Type} [Dec α] (v : Val) : Still (decM v : M α) := by
  unfold decM
  split
  · exact still_pure _
  · exact still_bad

variable [Stop] in
theorem still_kinds {α : Type} (ok : Kind → Kind → Bool) (a b : Val) :
    Still (kinds ok a b : M α) := by
  unfold kinds
  split
  · exact still_ite _ still_bad still_raise
  · exact still_bad

variable [Stop] in
theorem still_cmpMore (o : Cmp) (a b : Val) : Still (cmpMore o a b) := by
  unfold cmpMore
  split <;> first | exact still_pure _ | exact still_kinds _ _ _ | exact still_bad

variable [Stop] in
theorem still_binMore (o : Op) (a b : Val) : Still (binMore o a b) := by
  unfold binMore
  split <;> first | exact still_pure _ | exact still_kinds _ _ _

variable [Stop] in
theorem still_binSem (o : Op) (a b : Val) : Still (binSem o a b) := by
  unfold binSem
  split <;> first | exact still_pure _ | exact still_binMore _ _ _

variable [Stop] in
theorem still_cmpSem (c : Cmp) (a b : Val) : Still (cmpSem c a b) := by
  unfold cmpSem
  split <;> first
    | exact still_pure _
    | exact still_cmpMore _ _ _
    | (split <;> first | exact still_pure _ | exact still_bad)

/-- A handle read whose value nobody uses can be dropped: it cannot fail and changes nothing. -/
@[simp] theorem attr_drop {α β : Type} (r : Ref) (f : Handle → α) (k : M β) :
    (attr r f >>= fun _ => k) = k := M.ext fun _ _ => rfl

@[simp] theorem attr_map_const {α β : Type} (r : Ref) (f : Handle → α) (b : β) :
    (fun _ => b) <$> attr r f = pure b := M.ext fun _ _ => rfl

@[simp] theorem transition_drop {β : Type} (r : Ref) (k : M β) :
    (Core.transition r >>= fun _ => k) = k := by
  unfold Core.transition
  simp

/-- Python's `and` short-circuits, so a conjunction test is two nested tests. -/
theorem ite_and_nest {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem eqOn_bind_map_right {α β : Type} {P : World → Prop} {m : M α} {f : α → M β} {g : α → β}
    (hm : Still m) (h : ∀ a, EqOn P (f a) (pure (g a))) : EqOn P (m >>= f) (g <$> m) := by
  rw [← bind_pure_comp]
  exact eqOn_bind_right hm h

/-- A handle read on one side only: it cannot fail and changes nothing. -/
theorem eqOn_attr_left {α β : Type} {P : World → Prop} (r : Ref) (f : Handle → α) {F : α → M β}
    {G : M β} (h : ∀ a, EqOn P (F a) G) : EqOn P (attr r f >>= F) G := by
  intro e w hw
  rw [bind_run]
  exact h _ e w hw

@[simp] theorem transition_map_const {β : Type} (r : Ref) (b : β) :
    (fun _ => b) <$> Core.transition r = pure b := by
  unfold Core.transition
  simp

theorem eqOn_role_map_left {β : Type} {P : World → Prop} (r : Ref) (ρ : Role)
    (hP : ∀ w, P w → RoleIs r ρ w) {f : Role → β} {G : M β} (h : EqOn P (pure (f ρ)) G) :
    EqOn P (f <$> attr r Handle.role) G := by
  intro e w hw
  show (Res.ok (f (w.handle r).role),e,w) = G e w
  rw [hP w hw]
  exact h e w hw

theorem still_kept (r : Ref) : Still (Endpoint.kept r) := by
  unfold Endpoint.kept mayRefuse
  exact still_bind (still_attr _ _) fun _ => still_ite _ still_raise
    (still_bind (still_attr _ _) fun _ => still_ite _ still_raise
      (still_bind (still_look _) fun _ => still_pure _))

theorem still_live (r : Ref) : Still (Endpoint.live r) := by
  unfold Endpoint.live
  exact still_bind (still_kept r) fun _ => still_bind (still_attr _ _) fun _ =>
    still_ite _ still_raise (still_pure _)

/-- `Core.side r ρ` returns `r` only when the role of `r` is `ρ`; the rest may use that. -/
theorem eqOn_side {β : Type} {P : World → Prop} (r : Ref) (ρ : Role) {F G : Ref → M β}
    (h : EqOn (fun w => P w ∧ RoleIs r ρ w) (F r) (G r)) :
    EqOn P (Core.side r ρ >>= F) (Core.side r ρ >>= G) := by
  intro e w hw
  simp only [Core.side,bind_assoc]
  rw [bind_run,bind_run]
  simp only [attr,memory]
  by_cases hr : (w.handle r).role = ρ
  · simp only [hr,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,pure_bind]
    exact h e w ⟨hw,hr⟩
  · simp only [hr,ne_eq,not_false_eq_true,decide_true,↓reduceIte,raise_bind]

/-- Reads that the store and handle answer. -/
syntax "still" : tactic
macro_rules
  | `(tactic| still) => `(tactic| first
    | exact still_pure _ | exact still_raise | exact still_attr _ _ | exact still_ask _ _
    | exact still_row _ | exact still_find _ | exact still_look _
    | exact still_decM _ | exact still_binSem _ _ _ | exact still_cmpSem _ _ _
    | exact still_generation _ | exact still_mark _ | exact still_anchored _
    | (with_reducible apply still_map; still)
    | ((with_reducible refine still_bind ?_ fun _ => ?_) <;> still)
    | ((with_reducible apply still_ite) <;> still))

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

/-- Like `py_close`, but a test that both sides make is split without rewriting the whole goal,
so large goals do not exhaust `simp`. -/
syntax "py_close'" : tactic
macro_rules
  | `(tactic| py_close') => `(tactic| first
      | rfl
      | (apply Py.bind_ext; intro a; py_cases a <;> (try simp) <;> py_close')
      | (refine ite_congr rfl (fun hc => ?_) (fun hc => ?_) <;> (try simp [hc]) <;> py_close')
      | (split <;> (try simp [*]) <;> py_close')
      | skip)

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
