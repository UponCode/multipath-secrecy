import BCRun.Raw.ctlSettle
import BCRun.Final.Pad

set_option autoImplicit false

/-!
How many free decisions a piece of a command takes. This file is about the translation only.

`Env.choices` is a list, and a program that asks for a decision takes the first one. So the place of a decision in the list says who gets
it. `Decides w j m Q`: from the world `w`, with a list that begins with `j` times "no", the program `m` does the same whatever stands behind these
`j` decisions; if it returns, it has taken exactly `j` of them and `Q` holds. If it raises or is lost, nothing is said about what is left of
the list, and nothing is needed: the command is over.

`Joins w j m m'`: `m'` with "no" `j` times and then "yes" does what `m` does with "no" `j` times. `Joins.settle` is the use of it: in `settle`, for
every request and every world where Bob has accepted or fenced the block that Alice waits for, exactly four decisions come before the one of the `fence`.
-/
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-- The surroundings `e` with other free decisions. -/
def Env.saying (e : Env) (bs : List Bool) : Env := {e with choices := bs}
/-- `j` times "no", then `bs`. -/
def noes (j : Nat) (bs : List Bool) : List Bool := List.replicate j false ++ bs

theorem noes_add (j k : Nat) (bs : List Bool) : noes (j + k) bs = noes j (noes k bs) := by
  simp only [noes, ← List.append_assoc, List.replicate_append_replicate]
theorem Env.fault_saying (e : Env) (bs : List Bool) : (e.saying bs).fault = (e.fault.1, e.fault.2.saying bs) := rfl

/-- From `w` to `v` nothing has changed but the policy, the registry and the files with staging names. -/
structure Outside (w v : World) : Prop where
  store : v.store = w.store
  handle : v.handle = w.handle
  ctl : v.ctl = w.ctl
theorem Outside.refl (w : World) : Outside w w := ⟨rfl, rfl, rfl⟩
theorem Outside.trans {w v u : World} (h : Outside w v) (k : Outside v u) : Outside w u :=
  ⟨k.store.trans h.store, k.handle.trans h.handle, k.ctl.trans h.ctl⟩

/-- See the head of the file. -/
def Decides {α : Type} (w : World) (j : Nat) (m : M α) (Q : α → World → Prop) : Prop :=
  ∀ e : Env, ∃ (r : Res α) (e1 : Env) (v : World),
    (∀ bs, ∃ c, m (e.saying (noes j bs)) w = (r, e1.saying c, v) ∧ ∀ a, r = .ok a → c = bs) ∧ ∀ a, r = .ok a → Q a v

namespace Decides
variable {α β : Type} {w : World} {j k : Nat} {Q : α → World → Prop}

theorem pure (a : α) (h : Q a w) : Decides w 0 (Pure.pure a) Q := fun e =>
  ⟨.ok a, e, w, fun bs => ⟨bs, rfl, fun _ _ => rfl⟩, fun _ h' => by cases h'; exact h⟩
theorem raise : Decides w j (Host.raise : M α) Q := fun e => ⟨.raised, e, w, fun _ => ⟨_, rfl, nofun⟩, nofun⟩
theorem mono {m : M α} {P : α → World → Prop} (h : Decides w j m P) (i : ∀ a v, P a v → Q a v) : Decides w j m Q := fun e => by
  obtain ⟨r, e1, v, a, b⟩ := h e
  exact ⟨r, e1, v, a, fun x hx => i _ _ (b x hx)⟩
theorem bind {m : M β} {f : β → M α} {P : β → World → Prop} (h : Decides w j m P) (g : ∀ b v, P b v → Decides v k (f b) Q) :
    Decides w (j + k) (m >>= f) Q := fun e => by
  obtain ⟨r, e1, v, a, b⟩ := h e
  have run : ∀ bs, ∃ c, (m >>= f) (e.saying (noes (j + k) bs)) w = (match r with
      | .ok x => f x (e1.saying c) v
      | .raised => (.raised, e1.saying c, v)
      | .died => (.died, e1.saying c, v)) ∧ ∀ x, r = .ok x → c = noes k bs := fun bs => by
    obtain ⟨c, hm, hc⟩ := a (noes k bs)
    refine ⟨c, ?_, hc⟩
    rw [noes_add]
    simp only [Bind.bind, hm]
    cases r <;> rfl
  cases r with
  | ok x =>
    obtain ⟨r2, e2, v2, a2, b2⟩ := g x v (b x rfl) e1
    refine ⟨r2, e2, v2, fun bs => ?_, b2⟩
    obtain ⟨c, hr, hc⟩ := run bs
    obtain ⟨c2, h2, k2⟩ := a2 bs
    exact ⟨c2, by rw [hr, hc x rfl]; exact h2, k2⟩
  | raised => exact ⟨.raised, e1, v, fun bs => by obtain ⟨c, hr, _⟩ := run bs; exact ⟨c, hr, nofun⟩, nofun⟩
  | died => exact ⟨.died, e1, v, fun bs => by obtain ⟨c, hr, _⟩ := run bs; exact ⟨c, hr, nofun⟩, nofun⟩
/-- The first part takes no decision. -/
theorem after {m : M β} {f : β → M α} {P : β → World → Prop} (h : Decides w 0 m P) (g : ∀ b v, P b v → Decides v k (f b) Q) :
    Decides w k (m >>= f) Q := by have := h.bind g; rwa [Nat.zero_add] at this
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Decides w j m Q) (k : ¬c → Decides w j n Q) : Decides w j (if c then m else n) Q := by
  split <;> simp_all
theorem memory (f : World → α × World) (h : Q (f w).1 (f w).2) : Decides w 0 (Host.memory f) Q := fun e =>
  ⟨.ok (f w).1, e, (f w).2, fun bs => ⟨bs, rfl, fun _ _ => rfl⟩, fun _ h' => by cases h'; exact h⟩
theorem attr (r : Ref) (f : Handle → α) (h : Q (f (w.handle r)) w) : Decides w 0 (Host.attr r f) Q := memory _ h
theorem self (f : Control → α) (h : Q (f w.ctl) w) : Decides w 0 (self? f) Q := memory _ h
theorem access (f : World → Option (α × World)) (h : ∀ a v, f w = some (a, v) → Q a v) : Decides w 0 (Host.access f) Q := fun e => by
  unfold Host.access
  simp only [Env.fault_saying]
  rcases e.fault with ⟨x, e1⟩
  cases x with
  | none =>
    cases hf : f w with
    | none => exact ⟨.raised, e1, w, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
    | some y => exact ⟨.ok y.1, e1, y.2, fun bs => ⟨bs, rfl, fun _ _ => rfl⟩, fun _ h' => by cases h'; exact h _ _ hf⟩
  | refuse => exact ⟨.raised, e1, w, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
  | late => exact ⟨.raised, e1, w, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
  | die => exact ⟨.died, e1, w, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
  | dieLate => exact ⟨.died, e1, w, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
theorem look (f : World → α) (h : Q (f w) w) : Decides w 0 (Host.look f) Q := access _ fun _ _ e => by cases e; exact h
theorem find (f : World → Option α) (h : ∀ a, f w = some a → Q a w) : Decides w 0 (Host.find f) Q := access _ fun a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, hx, rfl, rfl⟩ := e; exact h _ hx
theorem mayRefuse {Q : Unit → World → Prop} (h : Q () w) : Decides w 0 Host.mayRefuse Q := look _ h
/-- A decision "no". -/
theorem choice {Q : Bool → World → Prop} (h : Q false w) : Decides w 1 Host.choice Q := fun e =>
  ⟨.ok false, e, w, fun bs => ⟨bs, rfl, fun _ _ => rfl⟩, fun _ h' => by cases h'; exact h⟩
theorem transaction (p : Part) {m : M α} (h : Decides w j m Q) : Decides w j (Host.transaction p m) Q := fun e => by
  unfold Host.transaction
  simp only [Env.fault_saying]
  rcases e.fault with ⟨x, e1⟩
  obtain ⟨r, e2, v, a, b⟩ := h e1
  cases x with
  | none =>
    cases r with
    | raised => exact ⟨.raised, e2, p.restore w v, fun bs => by obtain ⟨c, h1, _⟩ := a bs; exact ⟨c, by simp only [h1], nofun⟩, nofun⟩
    | died => exact ⟨.died, e2, p.restore w v, fun bs => by obtain ⟨c, h1, _⟩ := a bs; exact ⟨c, by simp only [h1], nofun⟩, nofun⟩
    | ok y =>
      have a' : ∀ bs, m (e1.saying (noes j bs)) w = (.ok y, e2.saying bs, v) := fun bs => by
        obtain ⟨c, h1, h2⟩ := a bs; rw [h1, h2 y rfl]
      simp only [a', Env.fault_saying]
      rcases e2.fault with ⟨x, e3⟩
      cases x with
      | none => exact ⟨.ok y, e3, v, fun bs => ⟨bs, rfl, fun _ _ => rfl⟩, b⟩
      | refuse => exact ⟨.raised, e3, _, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
      | late => exact ⟨.raised, e3, _, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
      | die => exact ⟨.died, e3, _, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
      | dieLate => exact ⟨.died, e3, _, fun bs => ⟨bs, rfl, nofun⟩, nofun⟩
  | refuse => exact ⟨.raised, e1, w, fun bs => ⟨_, rfl, nofun⟩, nofun⟩
  | late => exact ⟨.raised, e1, w, fun bs => ⟨_, rfl, nofun⟩, nofun⟩
  | die => exact ⟨.died, e1, w, fun bs => ⟨_, rfl, nofun⟩, nofun⟩
  | dieLate => exact ⟨.died, e1, w, fun bs => ⟨_, rfl, nofun⟩, nofun⟩
end Decides

/-- `m` changes no store, no handle and nothing of the controller, and takes no free decision. -/
def Passive {α : Type} (m : M α) : Prop := ∀ w, Decides w 0 m fun _ v => Outside w v

namespace Passive
variable {α β : Type}
theorem pure (a : α) : Passive (Pure.pure a) := fun w => .pure _ (.refl w)
theorem raise : Passive (Host.raise : M α) := fun _ => .raise
theorem bind {m : M β} {f : β → M α} (h : Passive m) (g : ∀ b, Passive (f b)) : Passive (m >>= f) := fun w =>
  (h w).after fun b v k => (g b v).mono fun _ _ l => k.trans l
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : Passive m) (k : Passive n) : Passive (if c then m else n) := by split <;> assumption
theorem attr (r : Ref) (f : Handle → α) : Passive (Host.attr r f) := fun w => .attr _ _ (.refl w)
theorem self (f : Control → α) : Passive (self? f) := fun w => .self _ (.refl w)
theorem access (f : World → Option (α × World)) (h : ∀ w a v, f w = some (a, v) → Outside w v) : Passive (Host.access f) := fun w =>
  .access _ (h w)
theorem look (f : World → α) : Passive (Host.look f) := fun w => .look _ (.refl w)
theorem find (f : World → Option α) : Passive (Host.find f) := fun w => .find _ fun _ _ => .refl w
theorem mayRefuse : Passive Host.mayRefuse := look _
theorem transaction (p : Part) {m : M α} (h : Passive m) : Passive (Host.transaction p m) := fun w => .transaction p (h w)
theorem each {σ : Type} (f : σ → β → M σ) (h : ∀ s x, Passive (f s x)) (xs : List β) : ∀ s, Passive (Host.each f s xs) := by
  induction xs with
  | nil => exact fun s => pure _
  | cons x xs ih => exact fun s => bind (h s x) ih
theorem at_ {m : M α} (h : Passive m) (w : World) : Decides w 0 m fun _ v => Outside w v := h w
end Passive
attribute [irreducible] Passive

/-- One rule for a passive program. -/
macro "passive_step" : tactic => `(tactic| first
  | intro _
  | assumption
  | with_reducible first
    | exact Passive.pure _ | exact Passive.raise | exact Passive.mayRefuse | exact Passive.attr _ _ | exact Passive.self _
    | exact Passive.look _ | exact Passive.find _
    | refine Passive.bind ?_ ?_ | refine Passive.ite ?_ ?_ | refine Passive.transaction _ ?_ | refine Passive.each _ ?_ _ _
  | dsimp only
  | split)
macro "passives" : tactic => `(tactic| repeat' passive_step)

namespace PassiveOf
theorem row (r : Ref) : Passive (Sql.row r) := .find _
theorem ask {α : Type} (r : Ref) (f : Device → α) : Passive (Sql.ask r f) := .bind (row r) fun _ => .pure _
theorem live (r : Ref) : Passive (Endpoint.live r) := by unfold Endpoint.live Endpoint.kept; passives
theorem read : Passive Policy.read := .find _
theorem edit (f : Policy → Policy) : Passive (Policy.edit f) := .access _ fun w a v e => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩
theorem siteRead (n : Nat) : Passive (Site.read n) := .look _
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) : Passive (Site.edit n f) := .access _ fun w a v e => by cases e; exact ⟨rfl, rfl, rfl⟩
theorem siteSpend (n m : Nat) (xs : List Nat) : Passive (Site.spend n m xs) := .access _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s, _, e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩
  · cases e
theorem floor : Passive Controller.floor := by
  have := read
  unfold Controller.floor; passives
theorem witness (a b c : Nat) (d : Nat × Nat) (e f : Bool) (g : Nat) (h : Bool) (i : List Nat) (j : Nat) (k : List Nat) (l : Option Nat) :
    Passive (witness a b c d e f g h i j k l) := by
  have h1 := siteRead; have h2 := siteEdit; have h3 := siteSpend
  unfold Host.witness connection
  repeat' first | exact h1 _ | exact h2 _ _ | exact h3 _ _ _ | passive_step
theorem identities (a b : Ref) (l d : Nat) : Passive (identities a b l d) := by unfold Host.identities; passives
theorem samePosition (p : Loose Position) (s : Option Spot) : Passive (samePosition p s) := by unfold Host.samePosition; passives
end PassiveOf

open BCRun (stepAs stepBody step_eq fenceAs fence_as settleAs settle_as)

/-- **A `_step` that only reads takes one decision**: whether the change count has moved. "No" leaves everything as it was. -/
theorem Decides.step {α : Type} {r : Ref} {m : M α} {w : World} {P : α → Prop} (h : Decides w 0 m fun a v => Outside w v ∧ P a) :
    Decides w 1 (Endpoint.step r m) fun a v => Outside w v ∧ P a := by
  rw [step_eq]
  unfold stepAs
  refine Decides.bind (j := 1) (k := 0) (P := fun z v => z.1 = false ∧ Outside w v ∧ P z.2) (.transaction _ ?_) ?_
  · unfold stepBody
    refine .after (.access (Q := fun _ v => v = w) _ fun a v e => ?_) fun x v hv => ?_
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, _, _, rfl⟩ := e; rfl
    subst hv
    refine .after (.attr (Q := fun _ u => u = v) _ _ rfl) fun g u hu => ?_
    subst hu
    refine .ite (fun _ => .raise) fun _ => ?_
    refine .after (.access (Q := fun _ v => v = u) _ fun a v e => ?_) fun y v hv => ?_
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, _, _, rfl⟩ := e; rfl
    subst hv
    refine .after (.attr (Q := fun _ u => u = v) _ _ rfl) fun k u hu => ?_
    subst hu
    refine .after (P := fun _ v => v = u) (.ite (fun _ => .pure _ rfl) fun _ =>
      .after (.find (Q := fun _ v => v = u) _ fun _ _ => rfl) fun _ v hv => by
        subst hv; exact .after (.attr (Q := fun _ u => u = v) _ _ rfl) fun _ u hu => .pure _ hu) fun bad v hv => ?_
    subst hv
    refine .ite (fun _ => .raise) fun _ => ?_
    refine .after (.access (Q := fun a u => u = v ∧ v.store r = some a) _ fun a u e => ?_) fun before u hu => ?_
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, h1, rfl, rfl⟩ := e; exact ⟨rfl, h1⟩
    obtain ⟨rfl, hb⟩ := hu
    refine .after h fun out v1 h1 => ?_
    refine .after (.access (Q := fun a u => u = v1 ∧ a = before) _ fun a u e => ?_) fun now u hu => ?_
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, h2, rfl, rfl⟩ := e
      rw [h1.1.store, hb] at h2; exact ⟨rfl, (Option.some.inj h2).symm⟩
    obtain ⟨rfl, rfl⟩ := hu
    rw [ite_eq_left rfl]
    refine Decides.bind (j := 1) (k := 0) (.choice (Q := fun b v => b = false ∧ v = u) ⟨rfl, rfl⟩) fun b v hv => ?_
    obtain ⟨rfl, rfl⟩ := hv
    rw [ite_eq_right (by simp)]
    exact .pure _ ⟨rfl, h1⟩
  · intro z v hz
    rw [ite_eq_right (by simp [hz.1])]
    exact .pure _ hz.2

/-- The name that Alice waits for, as the status reports it. -/
theorem Decides.status (r : Ref) (w : World) : Decides w 1 (Core.status r) fun s v => Outside w v ∧
    ∀ z, w.store r = some z → ∀ p, s.outstanding = some p → p.name = z.dev.outstanding := by
  unfold Core.status
  dsimp only
  refine Decides.bind (j := 1) (k := 0) (P := fun a v => Outside w v ∧
    ∀ z, w.store r = some z → ∀ p, a.1 = some p → p.name = z.dev.outstanding) (.step ?_) ?_
  · refine .after ((PassiveOf.ask r _).at_ w) fun _ v hv => ?_
    refine .after (P := fun a u => Outside w u ∧ ∀ z, w.store r = some z → a.outstanding = z.dev.outstanding) ?_ fun d v1 h1 => ?_
    · unfold Sql.ask Sql.row
      exact .after (.find (Q := fun a u => u = v ∧ v.store r = some a) _ fun a h => ⟨rfl, h⟩) fun a u h =>
        .pure _ ⟨by rw [h.1]; exact hv, fun z hz => by rw [hv.store, hz] at h; cases h.2; rfl⟩
    have ask := @PassiveOf.ask
    have rest : ∀ {α : Type} {m : M α} {P : α → Prop} {v1 : World}, Outside w v1 → Passive m → (∀ a, P a) →
        Decides v1 0 m fun a v => Outside w v ∧ P a := fun h i k => (i.at_ _).mono fun a _ l => ⟨h.trans l, k a⟩
    refine .after (rest (P := fun _ => True) h1.1 (.attr _ _) fun _ => trivial) fun label v2 h2 => ?_
    refine .after (rest (P := fun _ => True) h2.1 (.attr _ _) fun _ => trivial) fun depth v3 h3 => ?_
    refine .after (rest (P := fun _ => True) h3.1 (ask _ _) fun _ => trivial) fun _ v4 h4 => ?_
    refine .after (rest (P := fun _ => True) h4.1 (.attr _ _) fun _ => trivial) fun _ v5 h5 => ?_
    refine .after (rest (P := fun _ => True) h5.1 (by repeat' first | exact ask _ _ | passive_step) fun _ => trivial) fun x v6 h6 => ?_
    refine .after (rest (P := fun _ => True) h6.1 (ask _ _) fun _ => trivial) fun _ v7 h7 => ?_
    refine .pure _ ⟨h7.1, fun z hz p hp => ?_⟩
    dsimp only at hp
    split at hp
    · cases hp
    · cases hp; exact h1.2 z hz
  · rintro ⟨pending, _⟩ v ⟨h1, h2⟩
    refine .after (P := fun _ u => Outside v u) (.attr _ _ (.refl _)) fun _ u hu => ?_
    refine .after (P := fun _ y => Outside u y) (Passive.at_ (by passives) u) fun _ y hy => ?_
    exact .pure _ ⟨h1.trans (hu.trans hy), h2⟩

/-- `authorize` reads the status of both devices, and changes the policy and the registry only. -/
theorem Decides.authorize (req : Loose Request) (w : World) : Decides w 2 (Controller.authorize req) fun _ v => Outside w v := by
  unfold Controller.authorize
  have go : ∀ {β : Type} {m : M β} {k : Nat} {f : β → M Unit} {v : World}, Outside w v → Passive m →
      (∀ b u, Outside w u → Decides u k (f b) fun _ v => Outside w v) → Decides v k (m >>= f) fun _ v => Outside w v :=
    fun h i g => .after (i.at_ _) fun b u l => g b u (h.trans l)
  refine go (.refl _) (.self _) fun _ v h => ?_
  refine .ite (fun _ => .raise) fun _ => .transaction _ ?_
  refine go h PassiveOf.read fun p v h => ?_
  dsimp only
  refine go h (by passives) fun _ v h => ?_
  refine go h (by passives) fun _ v h => ?_
  refine go h (by repeat' first | exact PassiveOf.identities _ _ _ _ | passive_step) fun _ v h => ?_
  refine .ite (fun _ => .raise) fun _ => ?_
  refine go h (by repeat' first | exact PassiveOf.floor | exact PassiveOf.witness _ _ _ _ _ _ _ _ _ _ _ _ | passive_step) fun _ v h => ?_
  refine go h (.self _) fun _ v h => ?_
  refine Decides.bind (j := 1) (k := 1) (.status _ _) fun _ v h1 => ?_
  have h := h.trans h1.1
  refine go h (.self _) fun _ v h => ?_
  refine Decides.bind (j := 1) (k := 0) (.status _ _) fun _ v h1 => ?_
  have h := h.trans h1.1
  exact go h (PassiveOf.edit _) fun _ v h => .pure _ h

/-- At Bob, `_active` reads the status. -/
theorem Decides.active {r : Ref} {w : World} (h : (w.handle r).role = .bob) : Decides w 1 (Core.active r) fun _ v => Outside w v := by
  unfold Core.active
  refine .after (.attr (Q := fun a v => a = Role.bob ∧ v = w) _ _ ⟨h, rfl⟩) fun a v hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  refine Decides.bind (j := 1) (k := 0) (P := fun _ u => Outside v u) ?_ fun _ u hu => .ite (fun _ => .raise) fun _ => .pure _ hu
  rw [ite_eq_left (by rfl)]
  have k : Decides v 1 (do let i ← Core.status r; Pure.pure (decide (i.state ≠ .open))) fun _ u => Outside v u :=
    Decides.bind (j := 1) (k := 0) (.status r v) fun _ u hu => .pure _ hu.1
  exact k

/-! ### The decision about the change count -/

/-- `m` with "no" `j` times, and `m'` with "yes" behind them, do the same: they return the same value, or both raise, or both are lost, in the
same world. If they return, the same decisions are left. If they do not, `m'` may not even have come to its "yes": then it has no effect. -/
def Joins {α : Type} (w : World) (j : Nat) (m m' : M α) : Prop := ∀ (e : Env) (bs : List Bool), ∃ (r : Res α) (e1 e2 : Env) (v : World),
  m (e.saying (noes j bs)) w = (r, e1, v) ∧ m' (e.saying (noes j (true :: bs))) w = (r, e2, v) ∧ ∀ a, r = .ok a → e1 = e2

namespace Joins
variable {α β : Type} {w : World} {j k : Nat}

theorem raise : Joins w j (Host.raise : M α) Host.raise := fun _ _ => ⟨.raised, _, _, w, rfl, rfl, nofun⟩
/-- The same program first, as far as it takes `j` decisions. -/
theorem before {m : M β} {f f' : β → M α} {P : β → World → Prop} (h : Decides w j m P) (g : ∀ b v, P b v → Joins v k (f b) (f' b)) :
    Joins w (j + k) (m >>= f) (m >>= f') := fun e bs => by
  obtain ⟨r, e1, v, a, b⟩ := h e
  obtain ⟨c1, h1, k1⟩ := a (noes k bs)
  obtain ⟨c2, h2, k2⟩ := a (noes k (true :: bs))
  simp only [noes_add, Bind.bind, h1, h2]
  cases r with
  | ok x => rw [k1 x rfl, k2 x rfl]; exact g x v (b x rfl) e1 bs
  | raised => exact ⟨.raised, _, _, v, rfl, rfl, nofun⟩
  | died => exact ⟨.died, _, _, v, rfl, rfl, nofun⟩
theorem passive {m : M β} {f f' : β → M α} {P : β → World → Prop} (h : Decides w 0 m P) (g : ∀ b v, P b v → Joins v k (f b) (f' b)) :
    Joins w k (m >>= f) (m >>= f') := by have := before h g; rwa [Nat.zero_add] at this
/-- Whatever comes behind. -/
theorem then_ {m m' : M β} (h : Joins w j m m') (f : β → M α) : Joins w j (m >>= f) (m' >>= f) := fun e bs => by
  obtain ⟨r, e1, e2, v, h1, h2, k⟩ := h e bs
  simp only [Bind.bind, h1, h2]
  cases r with
  | ok x => rw [k x rfl]; exact ⟨_, _, _, _, rfl, rfl, fun _ _ => rfl⟩
  | raised => exact ⟨.raised, _, _, v, rfl, rfl, nofun⟩
  | died => exact ⟨.died, _, _, v, rfl, rfl, nofun⟩
theorem transaction (p : Part) {m m' : M α} (h : Joins w j m m') : Joins w j (Host.transaction p m) (Host.transaction p m') := fun e bs => by
  unfold Host.transaction
  simp only [Env.fault_saying]
  rcases e.fault with ⟨x, e0⟩
  obtain ⟨r, e1, e2, v, h1, h2, k⟩ := h e0 bs
  cases x with
  | none =>
    simp only [h1, h2]
    cases r with
    | ok y => rw [k y rfl]; exact ⟨_, _, _, _, rfl, rfl, fun _ _ => rfl⟩
    | raised => exact ⟨.raised, _, _, _, rfl, rfl, nofun⟩
    | died => exact ⟨.died, _, _, _, rfl, rfl, nofun⟩
  | refuse => exact ⟨.raised, _, _, w, rfl, rfl, nofun⟩
  | late => exact ⟨.raised, _, _, w, rfl, rfl, nofun⟩
  | die => exact ⟨.died, _, _, w, rfl, rfl, nofun⟩
  | dieLate => exact ⟨.died, _, _, w, rfl, rfl, nofun⟩
/-- The "yes" itself. -/
theorem choice : Joins w 0 (Pure.pure true) Host.choice := fun e bs => ⟨.ok true, e.saying bs, e.saying bs, w, rfl, rfl, fun _ _ => rfl⟩

/-- **A `_step` that writes what is there already.** Counting it as a change is the answer "yes". -/
theorem step {r : Ref} {m : M α} (h : Decides w 0 m fun _ v => v.store r = w.store r) :
    Joins w 0 (stepAs (Pure.pure true) r m) (Endpoint.step r m) := by
  rw [step_eq]
  unfold stepAs
  refine then_ (.transaction _ ?_) _
  unfold stepBody
  refine passive (.access (Q := fun _ v => v = w) _ fun a v e => ?_) fun x v hv => ?_
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; rfl
  subst hv
  refine passive (.attr (Q := fun _ u => u = v) _ _ rfl) fun g u hu => ?_
  subst hu
  split
  · exact raise
  refine passive (.access (Q := fun _ v => v = u) _ fun a v e => ?_) fun y v hv => ?_
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, rfl⟩ := e; rfl
  subst hv
  refine passive (.attr (Q := fun _ u => u = v) _ _ rfl) fun k u hu => ?_
  subst hu
  refine passive (P := fun _ v => v = u) (.ite (fun _ => .pure _ rfl) fun _ =>
    .after (.find (Q := fun _ v => v = u) _ fun _ _ => rfl) fun _ v hv => by
      subst hv; exact .after (.attr (Q := fun _ u => u = v) _ _ rfl) fun _ u hu => .pure _ hu) fun bad v hv => ?_
  subst hv
  split
  · exact raise
  refine passive (.access (Q := fun a u => u = v ∧ v.store r = some a) _ fun a u e => ?_) fun before u hu => ?_
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, h1, rfl, rfl⟩ := e; exact ⟨rfl, h1⟩
  obtain ⟨rfl, hb⟩ := hu
  refine passive h fun out v1 h1 => ?_
  refine passive (.access (Q := fun a u => u = v1 ∧ a = before) _ fun a u e => ?_) fun now u hu => ?_
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, h2, rfl, rfl⟩ := e
    rw [h1, hb] at h2; exact ⟨rfl, (Option.some.inj h2).symm⟩
  obtain ⟨rfl, rfl⟩ := hu
  rw [ite_eq_left rfl, ite_eq_left rfl]
  exact then_ choice _
end Joins

/-- **`fence` of a name that Bob's floor has reached already**, by accepting the block or by an earlier fence. One decision before it, for the status, and then its own. -/
theorem Joins.fence {r : Ref} {x : Spot} {w : World} (h : ∀ z, w.store r = some z → x.name ≤ z.dev.floor) :
    Joins w 1 (fenceAs (pure true) r x) (Core.fence r x) := by
  rw [fence_as]
  unfold fenceAs
  have flat : ∀ {β : Type} (f : Ref → M β), (Core.stream r .bob >>= f) =
      (attr r Handle.role >>= fun a => if a ≠ .bob then Host.raise else Endpoint.live r >>= fun _ => f r) := fun f => by
    simp only [Core.stream, Core.side, tr, decide_eq_true_eq]
  rw [flat, flat]
  refine passive (.attr (Q := fun a v => a = (w.handle r).role ∧ v = w) _ _ ⟨rfl, rfl⟩) fun a v hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  by_cases bob : (v.handle r).role = .bob
  rotate_left
  · rw [ite_eq_left bob, ite_eq_left bob]; exact raise
  rw [ite_eq_right (by simp [bob]), ite_eq_right (by simp [bob])]
  refine passive ((PassiveOf.live r).at_ v) fun _ v1 h1 => ?_
  refine before (j := 1) (k := 0) (.active (by rw [h1.handle]; exact bob)) fun _ v2 h2 => ?_
  have h3 := h1.trans h2
  refine passive ((Passive.attr _ _).at_ v2) fun _ v4 h4 => ?_
  refine passive (Passive.at_ (by passives) v4) fun _ v5 h5 => ?_
  have h6 := (h3.trans h4).trans h5
  split
  · exact raise
  refine then_ ?_ _
  rw [← step_eq]
  refine step ?_
  refine .after (P := fun a u => Outside v5 u ∧ ∀ z, v.store r = some z → a = z.dev.floor) ?_ fun a u hu => ?_
  · unfold Sql.ask Sql.row
    refine .after (.find (Q := fun a u => u = v5 ∧ v5.store r = some a) _ fun a h => ⟨rfl, h⟩) fun a u hu =>
      .pure _ ⟨by rw [hu.1]; exact .refl _, fun z hz => ?_⟩
    have := hu.2
    rw [h6.store, hz] at this; cases this; rfl
  refine .after (P := fun _ y => y.store r = v5.store r) ?_ fun _ y hy => .pure _ hy
  unfold Sql.setDev Sql.dev Sql.exec
  refine .access _ fun _ y hy => ?_
  cases hz : u.store r with
  | none => rw [hz] at hy; cases hy
  | some z =>
    have hz0 : v.store r = some z := by rw [← h6.store, ← hu.1.store]; exact hz
    have hf := h z hz0
    have ha := hu.2 z hz0
    simp only [hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨-, rfl⟩ := hy
    have same : rule Dispatch.fenceDecisionTree a x.name 0 0 0 = z.dev.floor := by
      rw [BCRun.fence_max, ha]; omega
    have back : ({z with dev := {z.dev with floor := rule Dispatch.fenceDecisionTree a x.name 0 0 0}} : Store) = z := by rw [same]
    show put u.store r (some {z with dev := {z.dev with floor := rule Dispatch.fenceDecisionTree a x.name 0 0 0}}) r = v5.store r
    rw [back, ← hz, put_self, hu.1.store]

/-- **`settle` where Bob has accepted or fenced the block already**: with "no" four times and then "yes", the translation does what `settle` does if every
UPDATE of the `fence` counts as a change. The four are the readings of the status before: both devices in `authorize`, then Alice in `settle`
and Bob in `fence`. A `settle` that is refused or lost before the fence does the same with and without the fifth decision. -/
theorem Joins.settle {w : World} (req : Loose Request) (position : Loose Position) (retire : Loose Bool)
    (h : ∀ za zb, w.store w.ctl.a = some za → w.store w.ctl.b = some zb → 12 ≤ za.dev.outstanding ∧ za.dev.outstanding ≤ zb.dev.floor)
    (ha : w.store w.ctl.a ≠ none) (hb : w.store w.ctl.b ≠ none) :
    Joins w 4 (settleAs (pure true) req position retire) (Controller.settle req position retire) := by
  rw [settle_as]
  unfold settleAs
  simp only [← fence_as]
  refine before (j := 2) (k := 2) (.authorize req w) fun _ v1 h1 => ?_
  refine passive (.self (Q := fun a v => a = w.ctl.a ∧ v = v1) _ ⟨by rw [h1.ctl], rfl⟩) fun a v hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  refine before (j := 1) (k := 1) (P := fun s u => Outside v u ∧ ∀ z, v.store w.ctl.a = some z → ∀ p, s = some p → p.name = z.dev.outstanding)
    (Decides.bind (j := 1) (k := 0) (.status _ _) fun s u hu => .pure _ hu) fun s u hu => ?_
  refine passive (P := fun p u' => Outside u u' ∧ s = some p) ?_ fun p u' hu' => ?_
  · unfold samePosition
    split
    · exact .ite (fun _ => .pure _ ⟨.refl _, rfl⟩) fun _ => .raise
    · exact .raise
  obtain ⟨za, hza⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨zb, hzb⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨l1, l2⟩ := h za zb hza hzb
  have name : p.name = za.dev.outstanding := hu.2 za (by rw [h1.store]; exact hza) p hu'.2
  have out := (h1.trans hu.1).trans hu'.1
  have large : ¬ decide (p.name < 12) = true := by simp; omega
  rw [ite_eq_right large, ite_eq_right large]
  split
  · exact raise
  refine passive (.self (Q := fun a v => a = w.ctl.a ∧ v = u') _ ⟨by rw [out.ctl], rfl⟩) fun a v' hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  refine passive (.self (Q := fun a v => a = w.ctl.b ∧ v = v') _ ⟨by rw [out.ctl], rfl⟩) fun a v'' hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  exact then_ (fence fun z hz => by rw [out.store, hzb] at hz; cases hz; omega) _
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
