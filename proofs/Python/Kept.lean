import Python.Worlds
set_option autoImplicit false

/-!
What the controller relies on between its calls: the controller memory, the role and the start
cap of every handle, and the device part of every store. The site ledger, the policy, anchors,
marks and the rest of a store may change.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py

variable [Stop] in
@[simp] theorem decM_tuple_list {α : Type} [Dec α] (vs : List Val) :
    (decM (.tuple vs) : M (List α)) = decM (.list vs) := rfl

variable [Stop] in
@[simp] theorem decM_list_cons_enc {α : Type} [Enc α] [Dec α] [Round α] (a : α) (vs : List Val) :
    (decM (.list (enc a :: vs)) : M (List α)) = (a :: ·) <$> (decM (.list vs) : M (List α)) := by
  simp only [decM,Dec.dec,List.mapM_cons,Round.round]
  cases h : vs.mapM (Dec.dec (α := α)) <;> simp [] <;> rfl

instance : EqEnc Nat := ⟨fun a b => by
  simp only [enc_nat_def,eqSem]
  by_cases h : a = b <;> simp [h] <;> omega,plain_nat,fun _ _ => by simp [enc_nat_def]⟩

instance {α β : Type} [Enc α] [Enc β] [DecidableEq α] [DecidableEq β] [EqEnc α] [EqEnc β] :
    EqEnc (α × β) := ⟨fun p q => by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  show eqSem (.tuple [enc a, enc b]) (.tuple [enc c, enc d]) = _
  simp only [eqSem,eqSem.eqSeq,EqEnc.eq,Bool.and_true,Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;> simp [h₁,h₂],fun p => by
  obtain ⟨a,b⟩ := p
  simp [EqEnc.plain],fun p q => by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  show Val.numBytes (.tuple [enc a, enc b]) (.tuple [enc c, enc d]) = false
  simp [EqEnc.mix]⟩

/-- `==` is known for a sequence of encoded values of such a type. -/
@[simp] theorem plainSeq_enc {α : Type} [Enc α] [DecidableEq α] [EqEnc α] :
    ∀ xs : List α, Val.plain.plainSeq (xs.map enc) = true
  | [] => rfl
  | x :: xs => by simp [EqEnc.plain,plainSeq_enc xs]

/-- Two sequences of encoded values of such a type hold no number against a byte string. -/
@[simp] theorem numBytesSeq_enc {α : Type} [Enc α] [DecidableEq α] [EqEnc α] :
    ∀ xs ys : List α, Val.numBytes.numBytesSeq (xs.map enc) (ys.map enc) = false
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [EqEnc.mix,numBytesSeq_enc xs ys]

variable [Stop] in
/-- `_identities(...) != (left, right)`: a pair against a tuple of two numbers. -/
@[simp] theorem cmp_ne_pair (p : Nat × Nat) (l r : Nat) :
    cmpSem .ne (enc p) (.tuple [enc l, enc r]) = pure (decide (p ≠ (l,r))) :=
  cmp_ne_enc p (l,r)

/-- The part of a world that the conditions of the controller theorems read. -/
def sig (w : World) : Control × (Ref → Role × Nat) × (Ref → Option Device) :=
  (w.ctl, fun r => ((w.handle r).role,(w.handle r).startCap), fun r => (w.store r).map (·.dev))

/-- Every successful run keeps `sig`. -/
def SigKeep {α : Type} (m : M α) : Prop := ∀ e w a e' w', m e w = (.ok a,e',w') → sig w' = sig w

/-- A condition that reads only `sig`. -/
def BySig (Φ : World → Prop) : Prop := ∀ w v, sig w = sig v → (Φ w ↔ Φ v)

theorem okInto_of_sigKeep {α : Type} {Φ : World → Prop} {m : M α} (hm : SigKeep m) (hΦ : BySig Φ) :
    OkInto Φ Φ m := fun e w a e' w' hw hr => (hΦ w' w (hm e w a e' w' hr)).2 hw

theorem sigKeep_of_still {α : Type} {m : M α} (hm : Still m) : SigKeep m := by
  intro e w a e' w' hr
  have hs := hm e w
  rw [hr] at hs
  simp only at hs
  rw [hs]

theorem sigKeep_bind {α β : Type} {m : M α} {f : α → M β} (hm : SigKeep m) (hf : ∀ a, SigKeep (f a)) :
    SigKeep (m >>= f) := by
  intro e w b e' w' hr
  rw [bind_run] at hr
  rcases h : m e w with ⟨r,e₁,w₁⟩
  rw [h] at hr
  cases r with
  | ok a => rw [hf a e₁ w₁ b e' w' hr,hm e w a e₁ w₁ h]
  | raised => cases hr
  | died => cases hr

theorem sigKeep_ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : SigKeep a) (hb : SigKeep b) :
    SigKeep (if c then a else b) := by
  by_cases hc : c
  · simp only [hc]; exact ha
  · simp only [hc]; exact hb

theorem sigKeep_transaction {α : Type} (p : Part) {b : M α} (hb : SigKeep b) :
    SigKeep (transaction p b) := by
  intro e w a e' w' hr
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
  exact hb e₁ w _ e₂ w₂ h

theorem sigKeep_access {α : Type} (f : World → Option (α × World))
    (hf : ∀ w a v, f w = some (a,v) → sig v = sig w) : SigKeep (access f) := by
  intro e w a e' w' hr
  unfold access at hr
  rcases hfe : e.fault with ⟨k,e₁⟩
  rw [hfe] at hr
  cases k <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  rcases h : f w with _ | ⟨b,v⟩ <;> rw [h] at hr <;> simp only [Prod.mk.injEq,reduceCtorEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact hf w b v h

theorem sigKeep_site_edit (pair : Nat) (f : SiteRow → SiteRow) : SigKeep (Site.edit pair f) :=
  sigKeep_access _ fun w a v h => by cases h; rfl

theorem sigKeep_site_spend (pair epoch : Nat) (names : List Nat) : SigKeep (Site.spend pair epoch names) := by
  apply sigKeep_access
  intro w a v h
  unfold Site.spend at h
  rcases hs : w.site with _ | s <;> rw [hs] at h
  · cases h
  · simp only [Option.bind] at h
    by_cases hp : s.pair = pair <;> simp only [hp,↓reduceIte,reduceCtorEq] at h
    rcases hc : Commit.insertAll s.spent (names.map (epoch,·)) with _ | rows <;> rw [hc] at h
    · cases h
    · simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl

theorem sigKeep_policy_edit (f : Policy → Policy) : SigKeep (Policy.edit f) := by
  apply sigKeep_access
  intro w a v h
  rcases hp : w.policy with _ | p <;> rw [hp] at h <;> simp at h
  obtain ⟨_,rfl⟩ := h
  rfl

theorem sigKeep_connection {α : Type} {b : M α} (hb : SigKeep b) : SigKeep (connection b) :=
  sigKeep_bind (sigKeep_of_still (still_look _)) fun _ => hb

theorem sigKeep_setMark (r : Ref) (n : Nat) : SigKeep (Sql.setMark r n) := by
  apply sigKeep_access
  intro w a v h
  rcases hs : w.store r with _ | s <;> rw [hs] at h <;> simp at h
  obtain ⟨_,rfl⟩ := h
  simp only [sig,Prod.mk.injEq,true_and]
  funext q
  simp only [put]
  by_cases hq : q = r
  · subst hq; simp [hs]
  · simp [hq]

theorem sigKeep_setAttr_mark (r : Ref) :
    SigKeep (setAttr r fun h => {h with mark := h.mark + 1}) := by
  intro e w a e' w' hr
  simp only [setAttr,memory,Prod.mk.injEq] at hr
  obtain ⟨_,_,rfl⟩ := hr
  simp only [sig,Prod.mk.injEq,true_and,and_true]
  funext q
  simp only [put]
  by_cases hq : q = r
  · subst hq; simp
  · simp [hq]

theorem sigKeep_publishMark (r : Ref) : SigKeep (publishMark r) := by
  intro e w a e' w' hr
  unfold publishMark replace at hr
  rcases hf : e.fault with ⟨k,e₁⟩
  rw [hf] at hr
  cases k <;> simp only [reduceCtorEq,Prod.mk.injEq,false_and] at hr
  obtain ⟨_,_,rfl⟩ := hr
  rfl

/-- A step whose body keeps `sig` keeps it. -/
theorem sigKeep_step {α : Type} (q : Ref) {X : M α} (hX : SigKeep X) : SigKeep (Endpoint.step q X) := by
  unfold Endpoint.step Endpoint.writeAnchor
  refine sigKeep_bind (sigKeep_transaction _ ?_) fun c => ?_
  · refine sigKeep_bind (sigKeep_of_still (still_generation q)) fun _ => ?_
    refine sigKeep_bind (sigKeep_of_still (still_attr _ _)) fun _ => ?_
    refine sigKeep_ite _ (sigKeep_of_still still_raise) ?_
    refine sigKeep_bind (sigKeep_of_still (still_mark q)) fun _ => ?_
    refine sigKeep_bind (sigKeep_of_still (still_attr _ _)) fun _ => ?_
    refine sigKeep_bind (sigKeep_of_still (still_ite _ (still_pure _)
      (still_bind (still_anchored q) fun _ => still_bind (still_attr _ _) fun _ => still_pure _))) fun _ => ?_
    refine sigKeep_ite _ (sigKeep_of_still still_raise) ?_
    refine sigKeep_bind (sigKeep_of_still (still_row q)) fun _ => ?_
    refine sigKeep_bind hX fun _ => ?_
    refine sigKeep_bind (sigKeep_of_still (still_changed q _)) fun _ => ?_
    refine sigKeep_bind (sigKeep_ite _ ?_ (sigKeep_of_still (still_pure _))) fun _ =>
      sigKeep_of_still (still_pure _)
    exact sigKeep_bind (sigKeep_of_still (still_attr _ _)) fun _ =>
      sigKeep_bind (sigKeep_setMark q _) fun _ => sigKeep_of_still (still_pure _)
  · obtain ⟨c,o⟩ := c
    refine sigKeep_bind (sigKeep_ite _ ?_ (sigKeep_of_still (still_pure _))) fun _ =>
      sigKeep_of_still (still_pure _)
    exact sigKeep_bind (sigKeep_setAttr_mark q) fun _ =>
      sigKeep_bind (sigKeep_bind (sigKeep_publishMark q) fun _ => sigKeep_of_still (still_pure _))
        fun _ => sigKeep_of_still (still_pure _)

/-- Keeping `sig`, by the structure of a program. -/
syntax "sig_keep" : tactic
macro_rules
  | `(tactic| sig_keep) => `(tactic| first
    | (apply sigKeep_of_still; still)
    | with_reducible exact sigKeep_site_edit _ _ | with_reducible exact sigKeep_site_spend _ _ _
    | with_reducible exact sigKeep_policy_edit _
    | (with_reducible refine sigKeep_connection ?_; sig_keep)
    | (with_reducible refine sigKeep_transaction _ ?_; sig_keep)
    | (with_reducible refine sigKeep_step _ ?_; sig_keep)
    | ((with_reducible refine sigKeep_bind ?_ fun _ => ?_) <;> sig_keep)
    | ((with_reducible refine sigKeep_ite _ ?_ ?_) <;> sig_keep)
    | (split <;> sig_keep))

theorem sigKeep_witness (pair epoch serial : Nat) (marks : Nat × Nat) (publish revoke : Bool)
    (owner : Nat) (claim : Bool) (expected : List Nat) (successor : Nat) (names : List Nat)
    (label : Option Nat) :
    SigKeep (witness pair epoch serial marks publish revoke owner claim expected successor names label) := by
  unfold witness Site.read
  sig_keep

theorem sigKeep_status (r : Ref) : SigKeep (Core.status r) := by
  unfold Core.status
  sig_keep

theorem still_identities (a b : Ref) (label depth : Nat) : Still (identities a b label depth) := by
  unfold identities each each each
  dsimp only
  still

theorem still_self {α : Type} (f : Control → α) : Still (self? f) := fun _ _ => rfl
theorem still_policy_read : Still Policy.read := still_find _
theorem still_floor : Still Controller.floor := by
  unfold Controller.floor mayRefuse
  exact still_bind (still_look _) fun _ => still_bind (still_bind still_policy_read fun _ => still_pure _)
    fun _ => still_bind (still_look _) fun _ => still_pure _

macro_rules
  | `(tactic| still) => `(tactic| first
    | with_reducible exact still_self _ | with_reducible exact still_policy_read
    | with_reducible exact still_floor | with_reducible exact still_identities _ _ _ _)

macro_rules
  | `(tactic| sig_keep) => `(tactic| first
    | with_reducible exact sigKeep_witness _ _ _ _ _ _ _ _ _ _ _ _
    | with_reducible exact sigKeep_status _)

/-- On a successful run from a world in `P`, the result and the final world satisfy `R`. -/
def OkPost {α : Type} (P : World → Prop) (R : α → World → Prop) (m : M α) : Prop :=
  ∀ e w a e' w', P w → m e w = (.ok a,e',w') → R a w'

/-- A program that changes nothing on both sides; what its success shows may be used after it. -/
theorem eqOn_bind_post {α β : Type} {P : World → Prop} {R : α → World → Prop} {m : M α}
    {F G : α → M β} (hm : Still m) (hp : OkPost P R m)
    (h : ∀ a, EqOn (fun w => P w ∧ R a w) (F a) (G a)) : EqOn P (m >>= F) (m >>= G) := by
  intro e w hw
  rw [bind_run,bind_run]
  have hs := hm e w
  rcases hr : m e w with ⟨r,e',w'⟩
  rw [hr] at hs
  simp only at hs
  subst hs
  cases r with
  | ok a => exact h a e' w' ⟨hw,hp e w' a e' w' hw hr⟩
  | raised => rfl
  | died => rfl

/-- The same when the step keeps `sig` instead of changing nothing. -/
theorem eqOn_bind_sig {α β : Type} {P : World → Prop} {m₁ m₂ : M α} {F G : α → M β}
    (h : EqOn P m₁ m₂) (hm : SigKeep m₁) (hP : BySig P) (hk : ∀ a, EqOn P (F a) (G a)) :
    EqOn P (m₁ >>= F) (m₂ >>= G) :=
  eqOn_bind_map (Q := P) id (by simpa using h) (okInto_of_sigKeep hm hP) hk

/-- What one side of an agreement keeps, the other keeps too. -/
theorem okInto_of_eqOn {α β : Type} {P Q : World → Prop} {m₁ : M α} {m₂ : M β} (g : β → α)
    (h : EqOn P m₁ (g <$> m₂)) (hq : OkInto P Q m₂) : OkInto P Q m₁ := by
  intro e w a e' w' hw hr
  have h1 := h e w hw
  rw [map_run,hr] at h1
  rcases h2 : m₂ e w with ⟨r,e₂,w₂⟩
  rw [h2] at h1
  cases r with
  | ok b =>
    simp only [Prod.mk.injEq] at h1
    obtain ⟨_,he,hw₂⟩ := h1
    subst he hw₂
    exact hq e w b _ _ hw h2
  | raised => simp at h1
  | died => simp at h1

/-- A read of the controller memory: the rest may use the value read. -/
theorem eqOn_ctl {α β : Type} {P : World → Prop} (f : Control → α) {F G : α → M β}
    (h : ∀ a, EqOn (fun w => P w ∧ f w.ctl = a) (F a) (G a)) :
    EqOn P (self? f >>= F) (self? f >>= G) :=
  eqOn_bind_post (R := fun a w => f w.ctl = a) (fun _ _ => rfl)
    (fun e w a e' w' _ hr => by
      simp only [self?,memory,Prod.mk.injEq,Res.ok.injEq] at hr
      obtain ⟨rfl,_,rfl⟩ := hr
      rfl) h

theorem ite_run {α : Type} (c : Prop) [Decidable c] (m₁ m₂ : M α) (e : Env) (w : World) :
    (if c then m₁ else m₂) e w = if c then m₁ e w else m₂ e w := by
  by_cases hc : c <;> simp [hc]

theorem pure_run {α : Type} (a : α) (e : Env) (w : World) : (pure a : M α) e w = (.ok a,e,w) := rfl
theorem raise_run {α : Type} (e : Env) (w : World) : (raise : M α) e w = (.raised,e,w) := rfl

/-- `identities` succeeds only when the first handle is Alice's and the second is Bob's. -/
theorem identities_post (P : World → Prop) (a b : Ref) (label depth : Nat) :
    OkPost P (fun _ w => RoleIs a .alice w ∧ RoleIs b .bob w) (identities a b label depth) := by
  intro e w x e' w' _ hr
  have hs := still_identities a b label depth e w
  rw [hr] at hs
  simp only at hs
  subst hs
  unfold RoleIs
  have run : ∀ (c₁ c₂ : Prop), c₁ → c₂ → c₁ ∧ c₂ := fun _ _ h₁ h₂ => ⟨h₁,h₂⟩
  by_cases ha : (w'.handle a).role = Role.alice <;> by_cases hb : (w'.handle b).role = Role.bob
  · exact run _ _ ha hb
  all_goals exfalso
  all_goals simp only [identities,each,bind_run,ite_run,pure_run,raise_run,attr,memory] at hr
  · by_cases h1 : (w'.handle a).label = label <;> by_cases h2 : (w'.handle a).depth = depth <;>
      by_cases h3 : (w'.handle a).identity = 0 <;> simp [ha,hb,h1,h2,h3] at hr
  · simp [ha] at hr
  · simp [ha] at hr

theorem sigKeep_authorize (req : Loose Request) : SigKeep (Controller.authorize req) := by
  unfold Controller.authorize
  sig_keep

theorem startsWithinCap_iff (r : Ref) (w : World) : StartsWithinCap r w ↔
    ∀ d, (w.store r).map (·.dev) = some d → d.starts ≤ (w.handle r).startCap := by
  constructor
  · intro h d hd
    rcases hs : w.store r with _ | s <;> rw [hs] at hd <;> simp at hd
    exact hd ▸ h s hs
  · intro h s hs
    exact h s.dev (by rw [hs]; rfl)

theorem sig_parts {w v : World} (h : sig w = sig v) :
    w.ctl = v.ctl ∧ (∀ r, (w.handle r).role = (v.handle r).role ∧
      (w.handle r).startCap = (v.handle r).startCap) ∧
    (∀ r, (w.store r).map (·.dev) = (v.store r).map (·.dev)) := by
  simp only [sig,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,fun r => ?_,fun r => congrFun h3 r⟩
  have := congrFun h2 r
  simp only [Prod.mk.injEq] at this
  exact this

theorem bySig_and {Φ Ψ : World → Prop} (h₁ : BySig Φ) (h₂ : BySig Ψ) : BySig (fun w => Φ w ∧ Ψ w) :=
  fun w v h => and_congr (h₁ w v h) (h₂ w v h)

theorem bySig_ctl {α : Type} (f : Control → α) (a : α) : BySig (fun w => f w.ctl = a) :=
  fun w v h => by simp only; rw [(sig_parts h).1]

theorem bySig_role (r : Ref) (ρ : Role) : BySig (RoleIs r ρ) :=
  fun w v h => by unfold RoleIs; rw [((sig_parts h).2.1 r).1]

theorem bySig_starts (r : Ref) : BySig (StartsWithinCap r) := fun w v h => by
  rw [startsWithinCap_iff,startsWithinCap_iff,((sig_parts h).2.1 r).2,(sig_parts h).2.2 r]

theorem bySig_starts_ctl : BySig (fun w => StartsWithinCap w.ctl.a w) := fun w v h => by
  simp only
  rw [(sig_parts h).1]
  exact bySig_starts _ w v h

syntax "by_sig" : tactic
macro_rules
  | `(tactic| by_sig) => `(tactic| first
    | exact bySig_starts_ctl | exact bySig_ctl _ _ | exact bySig_role _ _ | exact bySig_starts _
    | (apply bySig_and <;> by_sig))

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
