import HostSizes

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Bounds that hold in every world that the translated controller reaches, whatever the surroundings did: the names of the
blocks and the two positions are below `2^31`, an opening row has at least one try left, a recorded place and an
unfinished intent name the next store of the same device, the two databases of the controller hold what Python expects.

CPython needs them where it is stricter than the translation: SQLite refuses integers from `2^63` on, `to_bytes` refuses
labels from `2^64` on, `Core.__init__` counts the blocks with large names.

The framework is that of `HostWidth.lean`: a predicate on worlds, one rule for each way to build a program, one lemma for
each function (`Tight.lean`). It is a separate pass, because the facts are others and because two of them depend on the
marks of open handles (`Marks`).
-/

/-- A session number, an epoch and limits that Python accepts for a store: the label is a number of eight bytes and not
zero, it is larger than the epoch, the epoch is below the limit of epochs, and the labels up to that limit fit. -/
def Allot (label depth starts cap : Nat) : Prop :=
  label < 18446744073709551616 ∧ label ≠ 0 ∧ depth < label ∧ depth < cap ∧ cap < 9223372036854775808 ∧
    4 ≤ starts ∧ starts < 9223372036854775808 ∧ label + cap - depth ≤ 18446744073709551616
/-- The next epoch of the same device. -/
theorem Allot.next {label depth starts cap : Nat} (h : Allot label depth starts cap) (k : depth + 1 < cap) :
    Allot (label + 1) (depth + 1) starts cap := by unfold Allot at *; omega

/-- The numbers of a store that Python can keep: `Allot` and two limits that are positive integers of SQLite. -/
def Caps (d : Device) : Prop :=
  Allot d.label d.depth d.startCap d.sessionCap ∧
    (1 ≤ d.checkCap ∧ d.checkCap < 9223372036854775808) ∧ 1 ≤ d.answerCap ∧ d.answerCap < 9223372036854775808

/-- What is known about the numbers of one device. They come from the arguments of `provision_pair`, so they are no fact about
every history. `wild`: nothing. `small`: they are small. `door`: they are small, and the store can be opened once more. `held`: they
are small, and the handle, which no function opens or closes, has these four numbers: label, epoch, limit of
starts, limit of epochs. -/
inductive Kind | wild | small | door | held (x : Nat × Nat × Nat × Nat)
def Kind.known : Kind → Prop | .wild => False | _ => True
/-- What is left when the process may have been lost: the handles are empty then. -/
def Kind.fall : Kind → Kind | .held _ => .small | k => k
/-- `kind`, and a bound for the number of keys that the store has released. -/
structure Lv where
  kind : Kind
  used : Nat
abbrev Lv.known (k : Lv) : Prop := k.kind.known
/-- `b` says no more than `a`. -/
def Lv.le (b a : Lv) : Prop := (b.kind = a.kind ∨ b.kind = .wild ∨ b.kind = .small ∧ a.known) ∧ a.used ≤ b.used
theorem Lv.le.known {a b : Lv} (h : Lv.le b a) (k : b.known) : a.known := by
  unfold Lv.known at *
  rcases h.1 with e | e | ⟨_,h⟩
  · rw [← e]; exact k
  · rw [e] at k; exact k.elim
  · exact h
theorem Lv.le.door {a b : Lv} (h : Lv.le b a) (k : b.kind = .door) : a.kind = .door := by
  rcases h.1 with e | e | ⟨e,_⟩
  · rw [← e]; exact k
  · rw [e] at k; cases k
  · rw [e] at k; cases k
theorem Lv.le.held {a b : Lv} (h : Lv.le b a) {x : Nat × Nat × Nat × Nat} (k : b.kind = .held x) : a.kind = .held x := by
  rcases h.1 with e | e | ⟨e,_⟩
  · rw [← e]; exact k
  · rw [e] at k; cases k
  · rw [e] at k; cases k
theorem Lv.le.refl (a : Lv) : Lv.le a a := ⟨.inl rfl,Nat.le_refl _⟩
def Lv.fall (k : Lv) : Lv := ⟨k.kind.fall,k.used⟩
theorem Lv.fall_le (k : Lv) : Lv.le k.fall k := by
  refine ⟨?_,Nat.le_refl _⟩
  rcases k with ⟨k,_⟩
  cases k
  case held x => exact .inr (.inr ⟨rfl,trivial⟩)
  all_goals exact .inl rfl
theorem Lv.fall_free (k : Lv) (x : Nat × Nat × Nat × Nat) : k.fall.kind ≠ .held x := by
  rcases k with ⟨k,_⟩
  cases k <;> exact nofun
theorem Lv.fall_fall (k : Lv) : k.fall.fall = k.fall := by
  rcases k with ⟨k,_⟩
  cases k <;> rfl

/-- One device store under the name `r`. -/
structure DeviceTight (k : Lv) (r : Ref) (d : Device) : Prop where
  names : ∀ x ∈ d.chunks, 8 ≤ x.1 ∧ x.1 < parentLimit
  floor : d.floor < parentLimit
  out : d.outstanding = 0 ∨ r.role = .alice ∧ 8 ≤ d.outstanding ∧ d.outstanding < parentLimit
  tries : ∀ o, d.opening = some o → 1 ≤ o.left ∧ o.left ≤ 8
  place : ∀ h, d.record = some h → h.place = r.next
  phase : d.phase ≤ 2 ∧ (r.role = .alice → d.phase = 0) ∧ (d.phase = 2 → d.depth ≠ 0)
  used : d.released ≤ k.used
  caps : k.known → Caps d
  old : k.known → ∀ o, d.opening = some o → o.old < 18446744073709551616

/-- What a change of the device part has to keep. -/
def Tuned (k : Lv) (r : Ref) (d d' : Device) : Prop :=
  DeviceTight k r d' ∧ (k.kind = .door → d.starts ≤ d.startCap → d'.starts ≤ d'.startCap)

/-- `DeviceTight`, the intent, the role, and what `Lv` adds. -/
structure StoreTight (k : Lv) (r : Ref) (s : Store) : Prop where
  dev : DeviceTight k r s.dev
  aim : ∀ p, s.intent = some p → p = r.next
  role : s.role = .bob → r.role = .bob
  door : k.kind = .door → s.generation + 1 < 9223372036854775808 ∧ s.dev.starts ≤ s.dev.startCap

/-- What is known about a handle. -/
def Num (k : Lv) (h : Handle) : Prop :=
  (k.known → h.label < 18446744073709551616) ∧
    ∀ x, k.kind = .held x → (h.label,h.depth,h.startCap,h.sessionCap) = x
theorem Num.blank {k : Lv} (n : ∀ x, k.kind ≠ .held x) : Num k .blank :=
  ⟨fun _ => by decide,fun x h => absurd h (n x)⟩

/-- The change counts are positive and the two stamps are drawn strings. -/
def PolicyTight (p : Policy) : Prop := (1 ≤ p.sender ∧ 1 ≤ p.receiver) ∧ p.prior ≠ 0 ∧ p.pending ≠ 0

/-- All files and handles. `κ`: how much is known about the numbers of each device (`Lv`). `θ`: what is known about the wiring of the
controller. -/
structure Tight (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (w : World) : Prop where
  store : ∀ r s, w.store r = some s → StoreTight (κ r) r s
  staged : ∀ r s, w.staged r = some (some s) → StoreTight (κ r) r s ∧ s.dev.released = 0 ∧ s.dev.starts = 0
  num : ∀ r, Num (κ r) (w.handle r)
  role : ∀ r, (w.handle r).role = .bob → r.role = .bob
  policy : ∀ p, w.policy = some p → PolicyTight p
  site : ∀ s, w.site = some s → s.high < 18446744073709551616
  wires : θ w.ctl.wires

/-- Nothing is known. -/
def Nil : Ref → Prop := fun _ => False
/-- `Lv.fall` everywhere. -/
def fall (κ : Ref → Lv) : Ref → Lv := fun r => (κ r).fall
theorem fall_fall (κ : Ref → Lv) : fall (fall κ) = fall κ := funext fun _ => Lv.fall_fall _
theorem fall_free (κ : Ref → Lv) : ∀ r x, (fall κ r).kind ≠ .held x := fun r => (κ r).fall_free
/-- Only the numbers of released keys are bounded. -/
def Zero (u : Ref → Nat) : Ref → Lv := fun r => ⟨.wild,u r⟩
theorem Zero.free {u : Ref → Nat} : ∀ r x, (Zero u r).kind ≠ .held x := fun _ _ => nofun
def Wild : Ref × Ref × Nat → Prop := fun _ => True

section Moves
variable {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {w v : World}

theorem Tight.lost (h : Tight κ θ w) (n : ∀ r x, (κ r).kind ≠ .held x) : Tight κ θ w.lost :=
  ⟨h.store,h.staged,fun r => Num.blank (n r),fun _ e => absurd e (by simp [World.lost,Handle.blank]),h.policy,h.site,h.wires⟩
theorem DeviceTight.loose {a b : Lv} {r : Ref} {d : Device} (h : DeviceTight a r d) (k : Lv.le b a) : DeviceTight b r d :=
  ⟨h.names,h.floor,h.out,h.tries,h.place,h.phase,Nat.le_trans h.used k.2,fun x => h.caps (k.known x),fun x => h.old (k.known x)⟩
theorem StoreTight.loose {a b : Lv} {r : Ref} {s : Store} (h : StoreTight a r s) (k : Lv.le b a) : StoreTight b r s :=
  ⟨h.dev.loose k,h.aim,h.role,fun x => h.door (k.door x)⟩
theorem Num.loose {a b : Lv} {x : Handle} (h : Num a x) (k : Lv.le b a) : Num b x :=
  ⟨fun y => h.1 (k.known y),fun y e => h.2 y (k.held e)⟩
theorem Tight.loose (h : Tight κ θ w) {κ' : Ref → Lv} {θ' : Ref × Ref × Nat → Prop} (a : ∀ r, Lv.le (κ' r) (κ r))
    (b : θ w.ctl.wires → θ' w.ctl.wires) : Tight κ' θ' w :=
  ⟨fun r s e => (h.store r s e).loose (a r),fun r s e => ⟨(h.staged r s e).1.loose (a r),(h.staged r s e).2⟩,fun r => (h.num r).loose (a r),
    h.role,h.policy,h.site,b h.wires⟩
theorem Tight.fallen (h : Tight κ θ w) : Tight (fall κ) θ w := h.loose (fun r => (κ r).fall_le) fun x => x
/-- Anchors and the other fields of the controller may change. -/
theorem Tight.outer (h : Tight κ θ w) (a : v.store = w.store) (b : v.staged = w.staged) (c : v.handle = w.handle)
    (d : v.policy = w.policy) (e : v.site = w.site) (f : v.ctl = w.ctl) : Tight κ θ v :=
  ⟨by rw [a]; exact h.store,by rw [b]; exact h.staged,by rw [c]; exact h.num,by rw [c]; exact h.role,by rw [d]; exact h.policy,
    by rw [e]; exact h.site,by rw [f]; exact h.wires⟩
theorem Tight.put_store (h : Tight κ θ w) (r : Ref) (t : Option Store) (k : ∀ s, t = some s → StoreTight (κ r) r s) :
    Tight κ θ {w with store := put w.store r t} :=
  ⟨fun q s hs => by
    by_cases e : q = r
    · subst e; exact k s (by simpa using hs)
    · exact h.store q s (by simpa only [put_other _ _ _ _ e] using hs),h.staged,h.num,h.role,h.policy,h.site,h.wires⟩
theorem Tight.put_staged (h : Tight κ θ w) (r : Ref) (t : Option (Option Store))
    (k : ∀ s, t = some (some s) → StoreTight (κ r) r s ∧ s.dev.released = 0 ∧ s.dev.starts = 0) : Tight κ θ {w with staged := put w.staged r t} :=
  ⟨h.store,fun q s hs => by
    by_cases e : q = r
    · subst e; exact k s (by simpa using hs)
    · exact h.staged q s (by simpa only [put_other _ _ _ _ e] using hs),h.num,h.role,h.policy,h.site,h.wires⟩
theorem Tight.put_handle (h : Tight κ θ w) (r : Ref) (t : Handle) (k : Num (κ r) t) (l : t.role = .bob → r.role = .bob) :
    Tight κ θ {w with handle := put w.handle r t} :=
  ⟨h.store,h.staged,fun q => by
    by_cases e : q = r
    · subst e; simpa using k
    · simpa only [put_other _ _ _ _ e] using h.num q,fun q hq => by
    by_cases e : q = r
    · subst e; exact l (by simpa using hq)
    · exact h.role q (by simpa only [put_other _ _ _ _ e] using hq),h.policy,h.site,h.wires⟩
theorem Tight.put_policy (h : Tight κ θ w) (t : Option Policy) (k : ∀ p, t = some p → PolicyTight p) :
    Tight κ θ {w with policy := t} := ⟨h.store,h.staged,h.num,h.role,k,h.site,h.wires⟩
theorem Tight.put_site (h : Tight κ θ w) (t : Option SiteRow) (k : ∀ s, t = some s → s.high < 18446744073709551616) :
    Tight κ θ {w with site := t} := ⟨h.store,h.staged,h.num,h.role,h.policy,k,h.wires⟩
theorem Tight.put_ctl (h : Tight κ θ w) (t : Control) (k : θ t.wires) : Tight κ θ {w with ctl := t} :=
  ⟨h.store,h.staged,h.num,h.role,h.policy,h.site,k⟩
theorem Tight.restore (p : Part) (h : Tight κ θ w) (k : Tight κ θ v) : Tight κ θ (p.restore w v) := by
  cases p with
  | store r => exact k.put_store r _ fun s hs => h.store r s hs
  | staged r => exact k.put_staged r _ fun s hs => h.staged r s hs
  | policy => exact k.put_policy _ h.policy
  | site => exact k.put_site _ h.site
end Moves

/-- The handles that are open: they have made a step. -/
def Marks (ρ : Ref → Prop) (w : World) : Prop := ∀ r, ρ r → 1 ≤ (w.handle r).mark
/-- `r` in addition. -/
def pin (ρ : Ref → Prop) (r : Ref) : Ref → Prop := fun x => x = r ∨ ρ x

/-- From a world with `Tight` every outcome of `m` leaves a world with `Tight` (after an error or the loss of the process, without
what `held` says), the open handles stay open when `m` returns,
and the returned value has `P`. The surroundings are arbitrary. -/
def Tightly (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (ρ : Ref → Prop) {α : Type} (m : M α) (P : α → Prop) : Prop :=
  ∀ w, Tight κ θ w → Marks ρ w → Sat m w (fun a v => Tight κ θ v ∧ Marks ρ v ∧ P a) (Tight (fall κ) θ)

/-- `Tightly` without a claim about the returned value. -/
abbrev Stays (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (ρ : Ref → Prop) {α : Type} (m : M α) : Prop :=
  Tightly κ θ ρ m fun _ => True

/-- `m` opens the handle `r`: when it returns, `r` has made a step too. -/
def Marking (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (ρ : Ref → Prop) (r : Ref) {α : Type} (m : M α) : Prop :=
  ∀ w, Tight κ θ w → Marks ρ w → Sat m w (fun _ v => Tight κ θ v ∧ Marks (pin ρ r) v) (Tight (fall κ) θ)

namespace Tightly
variable {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem mono {m : M α} {P' : α → Prop} (h : Tightly κ θ ρ m P) (k : ∀ a, P a → P' a) : Tightly κ θ ρ m P' :=
  fun w a b => (h w a b).mono (fun _ _ x => ⟨x.1,x.2.1,k _ x.2.2⟩) fun _ x => x
theorem stays {m : M α} (h : Tightly κ θ ρ m P) : Stays κ θ ρ m := h.mono fun _ _ => trivial

theorem pure (a : α) (h : P a) : Tightly κ θ ρ (Pure.pure a) P := fun _ x y => sat_pure _ ⟨x,y,h⟩
theorem raise : Tightly κ θ ρ (Host.raise : M α) P := fun _ x _ => sat_raise x.fallen
theorem bind {m : M α} {f : α → M β} (h : Tightly κ θ ρ m P) (k : ∀ a, P a → Tightly κ θ ρ (f a) Q) :
    Tightly κ θ ρ (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z)
theorem next {m : M α} {f : α → M β} (h : Stays κ θ ρ m) (k : ∀ a, Tightly κ θ ρ (f a) Q) :
    Tightly κ θ ρ (m >>= f) Q := bind h fun a _ => k a
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Tightly κ θ ρ m P) (k : ¬c → Tightly κ θ ρ n P) :
    Tightly κ θ ρ (if c then m else n) P := fun w x y => sat_ite (fun c => h c w x y) fun c => k c w x y

theorem memory (f : World → α × World)
    (h : ∀ w, Tight κ θ w → Marks ρ w → Tight κ θ (f w).2 ∧ Marks ρ (f w).2 ∧ P (f w).1) :
    Tightly κ θ ρ (Host.memory f) P := fun w x y => sat_memory _ (h w x y)
theorem attr (r : Ref) (f : Handle → α) (h : ∀ x : Handle, Num (κ r) x → (x.role = .bob → r.role = .bob) →
    (ρ r → 1 ≤ x.mark) → P (f x)) : Tightly κ θ ρ (Host.attr r f) P :=
  memory _ fun _ x y => ⟨x,y,h _ (x.num r) (x.role r) (y r)⟩
/-- The four numbers and the role stay, or are right after the write. -/
theorem setAttr (r : Ref) (f : Handle → Handle) (h : ∀ x : Handle, Num (κ r) x → Num (κ r) (f x))
    (l : ∀ x : Handle, (x.role = .bob → r.role = .bob) → (f x).role = .bob → r.role = .bob)
    (k : ρ r → ∀ x : Handle, 1 ≤ x.mark → 1 ≤ (f x).mark) : Stays κ θ ρ (Host.setAttr r f) :=
  memory _ fun w x y => ⟨x.put_handle r _ (h _ (x.num r)) (l _ (x.role r)),fun q e => by
    show 1 ≤ (put w.handle r (f (w.handle r)) q).mark
    by_cases n : q = r
    · subst n; rw [put_same]; exact k e _ (y q e)
    · rw [put_other _ _ _ _ n]; exact y q e,trivial⟩
theorem self (f : Control → α) (h : ∀ c : Control, θ c.wires → P (f c)) :
    Tightly κ θ ρ (Host.self? f) P := memory _ fun w x y => ⟨x,y,h w.ctl x.wires⟩
theorem setSelf (f : Control → Control) (h : ∀ c : Control, θ c.wires → θ (f c).wires) :
    Stays κ θ ρ (Host.setSelf f) := memory _ fun _ x y => ⟨x.put_ctl _ (h _ x.wires),y,trivial⟩

theorem access (f : World → Option (α × World))
    (h : ∀ w a v, Tight κ θ w → f w = some (a,v) → Tight κ θ v ∧ v.handle = w.handle ∧ P a) :
    Tightly κ θ ρ (Host.access f) P := fun w x y => sat_access _ (fun a v e => by
  obtain ⟨p,q,r⟩ := h w a v x e
  exact ⟨p,fun r e => by rw [q]; exact y r e,r⟩) x.fallen
theorem look (f : World → α) (h : ∀ w, Tight κ θ w → P (f w)) : Tightly κ θ ρ (Host.look f) P :=
  access _ fun _ _ _ x e => by cases e; exact ⟨x,rfl,h _ x⟩
theorem find (f : World → Option α) (h : ∀ w a, Tight κ θ w → f w = some a → P a) :
    Tightly κ θ ρ (Host.find f) P := access _ fun w a v x e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨b,hb,rfl,rfl⟩ := e
  exact ⟨x,rfl,h _ _ x hb⟩
theorem row (r : Ref) (P : Store → Prop) (h : ∀ s, StoreTight (κ r) r s → P s) : Tightly κ θ ρ (Sql.row r) P :=
  find _ fun _ s x e => h s (x.store r s e)
theorem ask (r : Ref) (f : Device → α) (h : ∀ d, DeviceTight (κ r) r d → P (f d)) :
    Tightly κ θ ρ (Sql.ask r f) P := bind (row r _ fun _ x => x) fun _ x => pure _ (h _ x.dev)
theorem exec (r : Ref) (f : Store → Option (α × Store))
    (h : ∀ s a t, StoreTight (κ r) r s → f s = some (a,t) → StoreTight (κ r) r t ∧ P a) :
    Tightly κ θ ρ (Sql.exec r f) P := access _ fun w a v x e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨⟨b,t⟩,hf,rfl,rfl⟩ := e
    obtain ⟨p,q⟩ := h s b t (x.store r s hs) hf
    exact ⟨x.put_store r _ fun u hu => by cases hu; exact p,rfl,q⟩
theorem dev (r : Ref) (f : Device → Option (α × Device))
    (h : ∀ d a t, DeviceTight (κ r) r d → f d = some (a,t) → Tuned (κ r) r d t ∧ P a) :
    Tightly κ θ ρ (Sql.dev r f) P := exec _ _ fun s a t x e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨⟨b,t⟩,hf,rfl,rfl⟩ := e
  exact ⟨⟨(h _ _ _ x.dev hf).1.1,x.aim,x.role,fun y => ⟨(x.door y).1,(h _ _ _ x.dev hf).1.2 y (x.door y).2⟩⟩,(h _ _ _ x.dev hf).2⟩
theorem setDev (r : Ref) (f : Device → Device) (h : ∀ d, DeviceTight (κ r) r d → Tuned (κ r) r d (f d)) :
    Stays κ θ ρ (Sql.setDev r f) := dev _ _ fun d _ _ x e => by cases e; exact ⟨h d x,trivial⟩
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device)
    (h : ∀ d, DeviceTight (κ r) r d → Tuned (κ r) r d (f d)) :
    Stays κ θ ρ (Sql.guarded r p f) := dev _ _ fun d _ _ x e => by
  split at e <;> cases e
  · exact ⟨h d x,trivial⟩
  · exact ⟨⟨x,fun _ y => y⟩,trivial⟩

theorem coin : Stays κ θ ρ Host.coin := fun _ x y => sat_coin (fun _ => ⟨x,y,trivial⟩) x.fallen
theorem token : Tightly κ θ ρ Host.token fun n => n ≠ 0 := fun _ x y => sat_token (fun _ => ⟨x,y,Nat.succ_ne_zero _⟩) x.fallen
theorem choice : Stays κ θ ρ Host.choice := fun _ x y => sat_choice fun _ => ⟨x,y,trivial⟩
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Stays κ θ ρ (ticketTest me other old new count names text) := fun _ x y =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => ⟨x,y,trivial⟩) x.fallen
theorem need (x : Option α) (h : ∀ a, x = some a → P a) : Tightly κ θ ρ (Host.need x) P := fun _ a b =>
  sat_need _ (fun c e => ⟨a,b,h c e⟩) a.fallen
theorem loose (x : Loose α) : Stays κ θ ρ x.need := by
  cases x
  · exact pure _ trivial
  · exact raise
theorem xorB (x y : Bytes) : Stays κ θ ρ (Host.xorB x y) := fun _ a b => sat_xorB _ _ (fun _ => ⟨a,b,trivial⟩) a.fallen
theorem durable (f : World → World) (h : ∀ w, Tight κ θ w → Tight κ θ (f w)) (k : ∀ w, (f w).handle = w.handle) :
    Stays κ θ ρ (Host.durable f) := fun w x y =>
  sat_durable _ ⟨h w x,fun r e => by rw [k]; exact y r e,trivial⟩ x.fallen (h w x).fallen
theorem replace (f : World → World) (h : ∀ w, Tight κ θ w → Tight κ θ (f w)) (k : ∀ w, (f w).handle = w.handle) :
    Stays κ θ ρ (Host.replace f) := fun w x y =>
  sat_replace _ ⟨h w x,fun r e => by rw [k]; exact y r e,trivial⟩ x.fallen ((h w x).fallen.lost (fall_free κ))
theorem edit (f : Policy → Policy) (h : ∀ p, PolicyTight p → PolicyTight (f p)) : Stays κ θ ρ (Policy.edit f) :=
  access _ fun w a v x e => by
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨p,hp,_,rfl⟩ := e
    exact ⟨x.put_policy _ fun q e => by cases e; exact h p (x.policy p hp),rfl,trivial⟩
theorem policyGuarded (p : Policy → Bool) (f : Policy → Policy) (h : ∀ p, PolicyTight p → PolicyTight (f p)) :
    Stays κ θ ρ (Policy.guarded p f) := access _ fun w a v x e => by
  simp only [Option.map_eq_some_iff] at e
  obtain ⟨q,hq,e⟩ := e
  split at e <;> cases e
  · exact ⟨x.put_policy _ fun q' e => by cases e; exact h q (x.policy q hq),rfl,trivial⟩
  · exact ⟨x,rfl,trivial⟩
theorem policyRead : Tightly κ θ ρ Policy.read PolicyTight := find _ fun _ p x e => x.policy p e
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) (h : ∀ s, (f s).high = s.high) : Stays κ θ ρ (Site.edit n f) :=
  access _ fun w a v x e => by
    cases e
    refine ⟨x.put_site _ fun s e => ?_,rfl,trivial⟩
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp e
    split
    · rw [h]; exact x.site t ht
    · exact x.site t ht
theorem spend (n m : Nat) (xs : List Nat) : Stays κ θ ρ (Site.spend n m xs) := access _ fun w a v x e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s,hs,e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e
    exact ⟨x.put_site _ fun t e => by cases e; exact x.site s hs,rfl,trivial⟩
  · cases e
theorem addRange (row : SiteRow) (h : row.high < 18446744073709551616) : Stays κ θ ρ (Site.addRange row) :=
  access _ fun w a v x e => by
    split at e
    · cases e; exact ⟨x.put_site _ fun t e => by cases e; exact h,rfl,trivial⟩
    · cases e

/-- A loop whose state keeps `I`. -/
theorem each {σ : Type} {I : σ → Prop} (f : σ → β → M σ) (xs : List β)
    (h : ∀ s x, x ∈ xs → I s → Tightly κ θ ρ (f s x) I) : ∀ s, I s → Tightly κ θ ρ (Host.each f s xs) I := by
  induction xs with
  | nil => exact fun s x => pure _ x
  | cons x xs ih =>
    exact fun s y => bind (h s x (List.mem_cons_self ..) y)
      (ih fun s _ hx => h s _ (List.mem_cons_of_mem _ hx))
theorem mapEach (f : α → M β) (xs : List α) (h : ∀ x ∈ xs, Stays κ θ ρ (f x)) : Stays κ θ ρ (Host.mapEach f xs) := by
  induction xs with
  | nil => exact pure _ trivial
  | cons x xs ih =>
    exact next (h x (List.mem_cons_self ..)) fun y =>
      next (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) fun ys => pure _ trivial

theorem transaction (p : Part) {m : M α} (h : Tightly κ θ ρ m P) : Tightly κ θ ρ (Host.transaction p m) P :=
  fun w x y => sat_transaction _ _ ((h w x y).mono (fun _ _ z => ⟨z,z.1.fallen,x.fallen.restore p z.1.fallen⟩)
    fun _ z => x.fallen.restore p z) x.fallen
theorem cleanup {m : M α} {n : M Unit} (h : Tightly κ θ ρ m P) (k : Stays (fall κ) θ Nil n) :
    Tightly κ θ ρ (Host.cleanup m n) P := fun w x y =>
  sat_cleanup _ _ ((h w x y).mono (fun _ _ z => z) fun v z =>
    ⟨z,(k v z nofun).mono (fun _ _ z => z.1) fun _ z => by rw [fall_fall] at z; exact z⟩)
theorem attempt {m : M Unit} (h : Stays (fall κ) θ Nil m) : Stays (fall κ) θ Nil (Host.attempt m) := fun w x y =>
  sat_attempt _ ((h w x y).mono (fun _ _ z => ⟨z.1,z.2.1,trivial⟩)
    fun _ z => ⟨⟨by rw [fall_fall] at z; exact z,nofun,trivial⟩,z⟩)

/-- `Tightly` at one world, and back. -/
theorem of {m : M α} (h : ∀ w, Tight κ θ w → Marks ρ w →
    Sat m w (fun a v => Tight κ θ v ∧ Marks ρ v ∧ P a) (Tight (fall κ) θ)) : Tightly κ θ ρ m P := h
theorem at_ {m : M α} (h : Tightly κ θ ρ m P) {w : World} (x : Tight κ θ w) (y : Marks ρ w) :
    Sat m w (fun a v => Tight κ θ v ∧ Marks ρ v ∧ P a) (Tight (fall κ) θ) := h w x y
end Tightly

namespace Marking
variable {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop} {r : Ref} {α β : Type} {P : α → Prop}

theorem raise : Marking κ θ ρ r (Host.raise : M α) := fun _ x _ => sat_raise x.fallen
theorem after {m : M α} {f : α → M β} (h : Tightly κ θ ρ m P) (k : ∀ a, P a → Marking κ θ ρ r (f a)) : Marking κ θ ρ r (m >>= f) :=
  fun w x y => sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z)
theorem before {m : M α} {f : α → M β} (h : Marking κ θ ρ r m) (k : ∀ a, Stays κ θ (pin ρ r) (f a)) : Marking κ θ ρ r (m >>= f) :=
  fun w x y => sat_bind ((h w x y).mono (fun a v z => (k a v z.1 z.2).mono (fun _ _ q => ⟨q.1,q.2.1⟩) fun _ q => q) fun _ z => z)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Marking κ θ ρ r m) (k : ¬c → Marking κ θ ρ r n) :
    Marking κ θ ρ r (if c then m else n) := fun w x y => sat_ite (fun c => h c w x y) fun c => k c w x y
/-- The mark is written. -/
theorem set (f : Handle → Handle) (h : ∀ x : Handle, Num (κ r) x → Num (κ r) (f x)) (l : ∀ x : Handle, (f x).role = x.role)
    (k : ∀ x : Handle, 1 ≤ (f x).mark) : Marking κ θ ρ r (Host.setAttr r f) := fun w x y => sat_setAttr _ _
  ⟨x.put_handle r _ (h _ (x.num r)) fun c => x.role r (by rw [← l]; exact c),fun q e => by
    show 1 ≤ (put w.handle r (f (w.handle r)) q).mark
    by_cases n : q = r
    · subst n; rw [put_same]; exact k _
    · rw [put_other _ _ _ _ n]; exact y q (e.resolve_left n)⟩
theorem transaction (p : Part) {m : M α} (h : Marking κ θ ρ r m) : Marking κ θ ρ r (Host.transaction p m) :=
  fun w x y => sat_transaction _ _ ((h w x y).mono (fun _ _ z => ⟨z,z.1.fallen,x.fallen.restore p z.1.fallen⟩)
    fun _ z => x.fallen.restore p z) x.fallen
theorem cleanup {m : M α} {n : M Unit} (h : Marking κ θ ρ r m) (k : Stays (fall κ) θ Nil n) :
    Marking κ θ ρ r (Host.cleanup m n) := fun w x y =>
  sat_cleanup _ _ ((h w x y).mono (fun _ _ z => z) fun v z =>
    ⟨z,(k v z nofun).mono (fun _ _ z => z.1) fun _ z => by rw [fall_fall] at z; exact z⟩)
theorem at_ {m : M α} (h : Marking κ θ ρ r m) {w : World} (x : Tight κ θ w) (y : Marks ρ w) :
    Sat m w (fun _ v => Tight κ θ v ∧ Marks (pin ρ r) v) (Tight (fall κ) θ) := h w x y
end Marking

/-- `Tight` except for the store `r`, which another content would repair. -/
def Almost (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (r : Ref) (v : World) : Prop :=
  ∃ t, Tight κ θ {v with store := put v.store r t}

/-- The body of a transaction on the store `r`. When it raises, `r` may be anything: the rollback restores it. -/
def Within (κ : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (ρ : Ref → Prop) (r : Ref) {α : Type} (m : M α)
    (P : α → Prop) : Prop :=
  ∀ w, Tight κ θ w → Marks ρ w → Sat m w (fun a v => Tight κ θ v ∧ Marks ρ v ∧ P a) (Almost (fall κ) θ r)

namespace Within
variable {κ : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop} {r : Ref} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem near {w : World} (h : Tight (fall κ) θ w) : Almost (fall κ) θ r w := ⟨w.store r,by rw [put_self]; exact h⟩
theorem whole {m : M α} (h : Tightly κ θ ρ m P) : Within κ θ ρ r m P := fun w x y =>
  (h w x y).mono (fun _ _ z => z) fun _ z => near z
theorem bind {m : M α} {f : α → M β} (h : Within κ θ ρ r m P) (k : ∀ a, P a → Within κ θ ρ r (f a) Q) :
    Within κ θ ρ r (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z)
theorem next {m : M α} {f : α → M β} (h : Stays κ θ ρ m) (k : ∀ a, Within κ θ ρ r (f a) Q) :
    Within κ θ ρ r (m >>= f) Q := bind (whole h) fun a _ => k a
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Within κ θ ρ r m P) (k : ¬c → Within κ θ ρ r n P) :
    Within κ θ ρ r (if c then m else n) P := fun w x y => sat_ite (fun c => h c w x y) fun c => k c w x y
theorem transaction {m : M α} (h : Within κ θ ρ r m P) : Tightly κ θ ρ (Host.transaction (.store r) m) P :=
  fun w x y => sat_transaction _ _ ((h w x y).mono (fun _ _ z => ⟨z,z.1.fallen,x.fallen.restore (.store r) z.1.fallen⟩) fun v z => by
    obtain ⟨t,z⟩ := z
    have k := z.put_store r (w.store r) fun s hs => x.fallen.store r s hs
    simp only [put_put] at k
    exact k) x.fallen
/-- Two statements in a row. Only the store after both of them has to be right. -/
theorem twice (f g : Device → Device) {k : Unit → M α}
    (h : ∀ d, DeviceTight (κ r) r d → Tuned (κ r) r d (g (f d))) (n : ∀ a, Within κ θ ρ r (k a) P) :
    Within κ θ ρ r (Sql.setDev r f >>= fun _ => Sql.setDev r g >>= k) P := fun w x y => by
  unfold Sql.setDev Sql.dev Sql.exec
  refine sat_bind (sat_access _ (fun _ v e => ?_) (near x.fallen))
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
  simp only [hs,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and] at e
  subst e
  refine sat_bind (sat_access _ (fun a v e => ?_) ⟨some s,?_⟩)
  · simp only [put_same,Option.map_some,put_put,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨_,rfl⟩ := e
    have k := x.store r s hs
    exact n a _ (x.put_store r _ fun u hu => by
      cases hu; exact ⟨(h _ k.dev).1,k.aim,k.role,fun y => ⟨(k.door y).1,(h _ k.dev).2 y (k.door y).2⟩⟩) y
  · simp only [put_put]
    exact x.fallen.put_store r _ fun u hu => by cases hu; exact x.fallen.store r s hs
end Within

/-! ### The one statement that counts released keys -/

/-- `Tightly` for a program that may release keys: `κ` is true before it and `κ'` after it. -/
def Leads (κ κ' : Ref → Lv) (θ : Ref × Ref × Nat → Prop) (ρ : Ref → Prop) {α : Type} (m : M α) (P : α → Prop) : Prop :=
  ∀ w, Tight κ θ w → Marks ρ w → Sat m w (fun a v => Tight κ' θ v ∧ Marks ρ v ∧ P a) (Tight (fall κ') θ)
/-- At most 8000 keys have been released since `κ`. -/
def bump (κ : Ref → Lv) : Ref → Lv := fun r => ⟨(κ r).kind,(κ r).used + 8000⟩
theorem bump_le (κ : Ref → Lv) (r : Ref) : Lv.le (bump κ r) (κ r) := ⟨.inl rfl,Nat.le_add_right _ _⟩

namespace Leads
variable {κ κ' κ2 : Ref → Lv} {θ : Ref × Ref × Nat → Prop} {ρ : Ref → Prop} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem fall_le (le : ∀ r, Lv.le (κ' r) (κ r)) (r : Ref) : Lv.le (fall κ' r) (fall κ r) := by
  have := le r
  unfold fall Lv.fall Lv.le Lv.known at *
  refine ⟨?_,this.2⟩
  rcases this.1 with e | e | ⟨e,k⟩
  · exact .inl (congrArg Kind.fall e)
  · exact .inr (.inl (congrArg Kind.fall e))
  · refine .inr (.inr ⟨congrArg Kind.fall e,?_⟩)
    revert k
    show (κ r).kind.known → (κ r).kind.fall.known
    cases (κ r).kind <;> exact fun k => k
theorem of (le : ∀ r, Lv.le (κ' r) (κ r)) {m : M α} (h : Tightly κ θ ρ m P) : Leads κ κ' θ ρ m P := fun w x y =>
  (h w x y).mono (fun _ _ z => ⟨z.1.loose le fun x => x,z.2⟩) fun _ z => z.loose (fall_le le) fun x => x
theorem bind {m : M α} {f : α → M β} (le : ∀ r, Lv.le (κ2 r) (κ' r)) (h : Leads κ κ' θ ρ m P)
    (k : ∀ a, P a → Leads κ' κ2 θ ρ (f a) Q) : Leads κ κ2 θ ρ (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z.loose (fall_le le) fun x => x)
theorem before {m : M α} {f : α → M β} (le : ∀ r, Lv.le (κ' r) (κ r)) (h : Tightly κ θ ρ m P)
    (k : ∀ a, P a → Leads κ κ' θ ρ (f a) Q) : Leads κ κ' θ ρ (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z.loose (fall_le le) fun x => x)
theorem next {m : M α} {f : α → M β} (le : ∀ r, Lv.le (κ' r) (κ r)) (h : Stays κ θ ρ m)
    (k : ∀ a, Leads κ κ' θ ρ (f a) Q) : Leads κ κ' θ ρ (m >>= f) Q := before le h fun a _ => k a
theorem after {m : M α} {f : α → M β} (h : Leads κ κ' θ ρ m P) (k : ∀ a, P a → Tightly κ' θ ρ (f a) Q) :
    Leads κ κ' θ ρ (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z)
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Leads κ κ' θ ρ m P) (k : ¬c → Leads κ κ' θ ρ n P) :
    Leads κ κ' θ ρ (if c then m else n) P := fun w x y => sat_ite (fun c => h c w x y) fun c => k c w x y
theorem transaction (p : Part) (le : ∀ r, Lv.le (κ' r) (κ r)) {m : M α} (h : Leads κ κ' θ ρ m P) :
    Leads κ κ' θ ρ (Host.transaction p m) P := fun w x y =>
  sat_transaction _ _ ((h w x y).mono (fun _ _ z => ⟨z,z.1.fallen,(x.fallen.loose (fall_le le) fun x => x).restore p z.1.fallen⟩)
    fun _ z => (x.fallen.loose (fall_le le) fun x => x).restore p z) (x.fallen.loose (fall_le le) fun x => x)
/-- The statement of `_released`. -/
theorem count (r : Ref) (n : Nat) (h : n ≤ 8000) :
    Leads κ (bump κ) θ ρ (Sql.setDev r fun d => {d with released := d.released + n}) fun _ => True := fun w x y => by
  have x' := x.loose (bump_le κ) (θ' := θ) fun x => x
  unfold Sql.setDev Sql.dev Sql.exec
  refine sat_access _ (fun _ v e => ?_) x'.fallen
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
  simp only [hs,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and] at e
  subst e
  have k := x.store r s hs
  refine ⟨x'.put_store r _ fun u hu => ?_,y,trivial⟩
  cases hu
  have k' := k.loose (bump_le κ r)
  exact ⟨⟨k.dev.names,k.dev.floor,k.dev.out,k.dev.tries,k.dev.place,k.dev.phase,Nat.add_le_add k.dev.used h,k'.dev.caps,k'.dev.old⟩,
    k.aim,k.role,k'.door⟩
theorem at_ {m : M α} (h : Leads κ κ' θ ρ m P) {w : World} (x : Tight κ θ w) (y : Marks ρ w) :
    Sat m w (fun a v => Tight κ' θ v ∧ Marks ρ v ∧ P a) (Tight (fall κ') θ) := h w x y
end Leads

attribute [irreducible] Tightly Marking Within Leads

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
