import HostBase
import HostGame

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Widths of the stored key material of profile 6, in every world that the translated controller
reaches.

CPython refuses some widths that the translation of `HostSource.lean` does not look at: `_ticket`
raises unless the carrying block has 1040 bytes, `ToeplitzHash` checks keys and masks, `receipt_cut`
and `receipt_parts` check the pads and the secret, `Endpoint.__init__` checks the round key, the data
key and the recovery rows. `Sized` states the widths that make these tests pass; it speaks of the store
files, of the successor stores under staging names and of the open handles.

The definitions and the rules are here; the functions and the histories are in `HostSizes.lean`:

* `Sizes.*`: from a world with `Sized`, every function of the translation leaves a world with `Sized`
  in every outcome: a result, an exception and a lost process, from any environment. So the
  widths hold between the calls inside one command too.
* `provision_sized`, `history_sized`: `Sized` holds after `provision_pair` and after any list of
  commands.

No condition on the environment is needed. In CPython `secrets.token_bytes(n)` has `n` bytes; a sample
of the model has any width, and the code itself refuses a wrong one: `provision` raises unless the seed
has 2272 bytes (`provision_seed`), and `Endpoint.start` raises unless the sample has 2192
(`start_sample`). The seed of a successor is `C.secret` of three blocks; `provision` checks it too.

The widths of the ticket, of the receipt and of the two parts of an opening row are those of the byte
functions. They are stated under `Shapes C`, which `profile6` has (`profile6_shapes`); the other widths
hold for every `Crypto`.
-/

/-- What `Material.from_raw` cuts from a round value of 1088 bytes. -/
structure MaterialSized (m : Material) : Prop where
  chunk : m.chunk.length = 1040
  ack : m.ack.length = 16
  first : m.first.length = 16
  second : m.second.length = 16

/-- A row `(name, first, second)` of the table `recovery`. Alice stores the two route frames of a
control block: a name of 4 bytes, a share of 1088 and a part of the tag of 16. Bob stores his
answer, a name and 16 bytes, and an empty second field. Every frame begins with the name of the row. -/
def RowSized (role : Role) (x : Nat × Bytes × Bytes) : Prop :=
  8 ≤ x.1 ∧ x.1 < 12 ∧ x.2.1.take 4 = word x.1 ∧
    match role with
    | .alice => x.2.1.length = 1108 ∧ x.2.2.length = 1108 ∧ x.2.2.take 4 = word x.1
    | .bob => x.2.1.length = 20 ∧ x.2.2 = []

/-- Widths of the byte functions that build a ticket and a receipt, on inputs of the widths of
profile 6. `secret` is not here, because `provision` checks its width. `roundTag` is not here either:
`Endpoint.start` joins the tag with 16 bytes and raises when the widths differ. -/
structure Shapes (C : Crypto) : Prop where
  ticket : ∀ role key old new x, x.length = 1040 →
    (C.ticket role key old new [8,9,10] 11 x).length = 1044
  receiptKey : ∀ p, p.length = 3072 → (C.receiptKey p).length = 736
  receiptMasks : ∀ p, p.length = 3072 → (C.receiptMasks p).length = 64
  receipt : ∀ role key masks old new s, key.length = 736 → masks.length = 64 → s.length = 2272 →
    (C.receipt role key masks old new s).length = 64

/-- Widths of the key material of one device store. `tries` bounds the checks left of the opening row
from above; that at least one is left is `OpeningOk` of `Python.ReachBound`. A recorded document is a
ticket for the issuer and a receipt for the taker. -/
structure DeviceSized (C : Crypto) (role : Role) (d : Device) : Prop where
  roundKey : d.roundKey.length = 1104
  dataKey : d.dataKey.length = 1040
  masks : ∀ x ∈ d.masks, x.2.length = 16
  chunks : ∀ x ∈ d.chunks, x.2.length = 1040
  recovery : ∀ x ∈ d.recovery, RowSized role x
  tries : ∀ o, d.opening = some o → o.left ≤ 8
  opening : Shapes C → ∀ o, d.opening = some o → o.key.length = 736 ∧ o.masks.length = 64
  record : Shapes C → ∀ h, d.record = some h → h.document.length = if h.issuer then 1044 else 64

/-- The store under the name `r` belongs to the role of `r` and has the widths of `DeviceSized`. -/
structure StoreSized (C : Crypto) (r : Ref) (s : Store) : Prop where
  role : s.role = r.role
  dev : DeviceSized C r.role s.dev

/-- A handle: a handle that has been opened (`identity ≠ 0`) holds keys of full width, and every pending
send has the widths of `MaterialSized`. A closed handle is `Handle.blank`: no keys, no pending send, and
the role `alice` whatever the reference is; so only the role `bob` tells the role of the reference. -/
structure HandleSized (r : Ref) (h : Handle) : Prop where
  role : h.role = .bob → r.role = .bob
  keys : (h.roundKey.length = 1104 ∧ h.dataKey.length = 1040) ∨
    (h.identity = 0 ∧ h.roundKey = [] ∧ h.dataKey = [])
  pending : ∀ x ∈ h.pending, MaterialSized x.2

/-- Every store in place, every successor written under a staging name and every handle has the widths
of profile 6, and the two handles that the controller names belong to Alice and to Bob. -/
structure Sized (C : Crypto) (w : World) : Prop where
  store : ∀ r s, w.store r = some s → StoreSized C r s
  staged : ∀ r s, w.staged r = some (some s) → StoreSized C r s
  handle : ∀ r, HandleSized r (w.handle r)
  left : w.ctl.a.role = .alice
  right : w.ctl.b.role = .bob

/-! The byte functions of profile 6. -/

theorem profile6_shapes : Shapes _root_.profile6 where
  ticket := fun role key old new x h => by
    have k := Transfer.tag_size
    simp only [_root_.profile6,List.length_append,k,xorBytes,List.length_zipWith,padded,
      List.length_replicate,List.length_take,h,word,List.length_map,List.length_range,mark,bigEndian,
      List.length_cons,List.length_nil,List.length_flatMap,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil]
    omega
  receiptKey := fun p h => by simp only [_root_.profile6,slice_length p 2272 3008 (by omega)]
  receiptMasks := fun p h => by simp only [_root_.profile6,List.length_drop,h]
  receipt := fun role key masks old new s _ _ _ => by
    have k := Transfer.tag_size
    simp only [_root_.profile6,List.length_flatMap,k]
    rfl

/-- The secret cut from three blocks has the width that `provision` asks for. -/
theorem profile6_secret (p : Bytes) (h : p.length = 3072) : (_root_.profile6.secret p).length = 2272 := by
  simp only [_root_.profile6,List.length_take,h]
  omega

/-- The hypothesis `Shapes` is a condition: byte functions that give nothing do not have it. -/
example : ¬ Shapes ⟨fun _ _ _ => [],fun _ _ _ _ _ _ _ => [],fun _ => [],fun _ => [],fun _ => [],
    fun _ _ _ _ _ _ => []⟩ := fun h => by
  have := h.receiptKey (List.replicate 3072 0) List.length_replicate
  cases this

/-! Pure facts about widths. -/

theorem word_four (n : Nat) : (word n).length = 4 := by simp [word]

theorem cut_sized {raw : Bytes} (h : raw.length = 1088) :
    MaterialSized (Material.mk (slice raw 0 (1024 + 16)) (slice raw (1024 + 16) (1024 + (2 * 16)))
      (slice raw (1024 + (2 * 16)) (1024 + (3 * 16))) (List.drop (1024 + (3 * 16)) raw)) :=
  ⟨slice_length _ _ _ (by omega),slice_length _ _ _ (by omega),slice_length _ _ _ (by omega),
    by simp only [List.length_drop,h]⟩

theorem value_sized {t : Table} {n i : Nat} {x : Bytes} (h : ∀ y ∈ t, y.2.length = n)
    (k : Sql.value t i = some x) : x.length = n := h _ (dictGet_mem k)

theorem whole_sized {d : Device} {n : Nat} (h : ∀ x ∈ d.chunks, x.2.length = n) :
    ∀ x ∈ Sql.whole d, x.2.length = n := by
  intro x hx
  simp only [Sql.whole,List.mem_filterMap,Option.map_eq_some_iff] at hx
  obtain ⟨i,_,y,hy,rfl⟩ := hx
  exact value_sized h hy

/-- Three blocks of 1040 bytes without their last 16 are 3072 bytes, as `receipt_cut` asks. -/
theorem pads_length : ∀ xs : List Bytes, (∀ x ∈ xs, x.length = 1040) →
    ((xs.map fun x => x.take 1024).flatten).length = 1024 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have a := h x (List.mem_cons_self ..)
    have b := pads_length xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_take,a,b,List.length_cons]
    omega

/-- The device that `provision` writes from a seed of 2272 bytes. -/
theorem fresh_sized {C : Crypto} (seed : Bytes) (label depth checkCap answerCap startCap sessionCap : Nat)
    (role : Role) (opening : Option Opening) (len : seed.length = 2272)
    (tries : ∀ o, opening = some o → o.left ≤ 8)
    (parts : Shapes C → ∀ o, opening = some o → o.key.length = 736 ∧ o.masks.length = 64) :
    DeviceSized C role
      (freshDevice seed label depth checkCap answerCap startCap sessionCap role opening) where
  roundKey := slice_length _ _ _ (by omega)
  dataKey := slice_length _ _ _ (by omega)
  masks := by
    intro x hx
    simp only [freshDevice,List.mem_map,List.mem_reverse,List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    show (slice seed (2144+16*i) (2144+16*i+16)).length = 16
    rw [slice_length _ _ _ (by omega)]
    omega
  chunks := nofun
  recovery := nofun
  tries := tries
  opening := parts
  record := fun _ => nofun

theorem blank_sized (r : Ref) : HandleSized r .blank :=
  ⟨nofun,.inr ⟨rfl,rfl,rfl⟩,nofun⟩

theorem empty_sized (C : Crypto) : Sized C .empty :=
  ⟨nofun,nofun,fun r => blank_sized r,rfl,rfl⟩

section Moves
variable {C : Crypto} {w v : World}

/-- A lost process leaves the files and blank handles. -/
theorem Sized.lost (h : Sized C w) : Sized C w.lost :=
  ⟨h.store,h.staged,fun r => blank_sized r,h.left,h.right⟩

/-- Marks, anchors, the policy, the site and the other fields of the controller may change. -/
theorem Sized.outer (h : Sized C w) (a : v.store = w.store) (b : v.staged = w.staged)
    (c : v.handle = w.handle) (d : v.ctl = w.ctl) : Sized C v :=
  ⟨by rw [a]; exact h.store,by rw [b]; exact h.staged,by rw [c]; exact h.handle,by rw [d]; exact h.left,
    by rw [d]; exact h.right⟩

theorem Sized.put_store (h : Sized C w) (r : Ref) (t : Option Store)
    (k : ∀ s, t = some s → StoreSized C r s) : Sized C {w with store := put w.store r t} :=
  ⟨fun q s hs => by
    by_cases e : q = r
    · subst e; exact k s (by simpa using hs)
    · exact h.store q s (by simpa only [put_other _ _ _ _ e] using hs),h.staged,h.handle,h.left,h.right⟩

theorem Sized.put_staged (h : Sized C w) (r : Ref) (t : Option (Option Store))
    (k : ∀ s, t = some (some s) → StoreSized C r s) : Sized C {w with staged := put w.staged r t} :=
  ⟨h.store,fun q s hs => by
    by_cases e : q = r
    · subst e; exact k s (by simpa using hs)
    · exact h.staged q s (by simpa only [put_other _ _ _ _ e] using hs),h.handle,h.left,h.right⟩

theorem Sized.put_handle (h : Sized C w) (r : Ref) (t : Handle) (k : HandleSized r t) :
    Sized C {w with handle := put w.handle r t} :=
  ⟨h.store,h.staged,fun q => by
    by_cases e : q = r
    · subst e; simpa using k
    · simpa only [put_other _ _ _ _ e] using h.handle q,h.left,h.right⟩

theorem Sized.restore (p : Part) (h : Sized C w) (k : Sized C v) : Sized C (p.restore w v) := by
  cases p with
  | store r => exact k.put_store r _ fun s hs => h.store r s hs
  | staged r => exact k.put_staged r _ fun s hs => h.staged r s hs
  | policy => exact k.outer rfl rfl rfl rfl
  | site => exact k.outer rfl rfl rfl rfl

end Moves

/-- The handle named by `ρ`, if any, carries the role of its reference. Only the taking of a ticket
needs it: Bob's side reads its role twice, and a blank handle has the role `alice`. -/
def Pins (ρ : Option Ref) (w : World) : Prop := ∀ r, ρ = some r → (w.handle r).role = r.role

/-- From a world with `Sized` every outcome of `m` leaves a world with `Sized`, the pinned handle keeps
its role when `m` returns, and the returned value has `P`. The environment is arbitrary. -/
def Yields (C : Crypto) (ρ : Option Ref) {α : Type} (m : M α) (P : α → Prop) : Prop :=
  ∀ w, Sized C w → Pins ρ w → Sat m w (fun a v => Sized C v ∧ Pins ρ v ∧ P a) (Sized C)

/-- `Yields` without a claim about the returned value. -/
abbrev Keeps (C : Crypto) (ρ : Option Ref) {α : Type} (m : M α) : Prop := Yields C ρ m fun _ => True

namespace Yields
variable {C : Crypto} {ρ : Option Ref} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem mono {m : M α} {P' : α → Prop} (h : Yields C ρ m P) (k : ∀ a, P a → P' a) : Yields C ρ m P' :=
  fun w a b => (h w a b).mono (fun _ _ x => ⟨x.1,x.2.1,k _ x.2.2⟩) fun _ x => x

theorem keeps {m : M α} (h : Yields C ρ m P) : Keeps C ρ m := h.mono fun _ _ => trivial

theorem pure (a : α) (h : P a) : Yields C ρ (Pure.pure a) P := fun _ x y => sat_pure _ ⟨x,y,h⟩
theorem raise : Yields C ρ (Host.raise : M α) P := fun _ x _ => sat_raise x
theorem bind {m : M α} {f : α → M β} (h : Yields C ρ m P) (k : ∀ a, P a → Yields C ρ (f a) Q) :
    Yields C ρ (m >>= f) Q := fun w x y =>
  sat_bind ((h w x y).mono (fun a v z => k a z.2.2 v z.1 z.2.1) fun _ z => z)
theorem next {m : M α} {f : α → M β} (h : Keeps C ρ m) (k : ∀ a, Yields C ρ (f a) Q) :
    Yields C ρ (m >>= f) Q := bind h fun a _ => k a
theorem ite {c : Prop} [Decidable c] {m n : M α} (h : c → Yields C ρ m P) (k : ¬c → Yields C ρ n P) :
    Yields C ρ (if c then m else n) P := fun w x y => sat_ite (fun c => h c w x y) fun c => k c w x y

theorem memory (f : World → α × World)
    (h : ∀ w, Sized C w → Pins ρ w → Sized C (f w).2 ∧ Pins ρ (f w).2 ∧ P (f w).1) :
    Yields C ρ (Host.memory f) P := fun w x y => sat_memory _ (h w x y)
theorem attr (r : Ref) (f : Handle → α)
    (h : ∀ x, HandleSized r x → (ρ = some r → x.role = r.role) → P (f x)) :
    Yields C ρ (Host.attr r f) P := memory _ fun _ x y => ⟨x,y,h _ (x.handle r) (y r)⟩
theorem setAttr (r : Ref) (f : Handle → Handle) (h : ∀ x, HandleSized r x → HandleSized r (f x))
    (k : ∀ x, (f x).role = x.role) : Keeps C ρ (Host.setAttr r f) :=
  memory _ fun w x y => ⟨x.put_handle r _ (h _ (x.handle r)),fun q e => by
    show (put w.handle r (f (w.handle r)) q).role = q.role
    by_cases n : q = r
    · subst n; rw [put_same,k]; exact y q e
    · rw [put_other _ _ _ _ n]; exact y q e,trivial⟩
theorem self (f : Control → α) (h : ∀ c, c.a.role = .alice → c.b.role = .bob → P (f c)) :
    Yields C ρ (Host.self? f) P := memory _ fun w x y => ⟨x,y,h w.ctl x.left x.right⟩
theorem setSelf (f : Control → Control)
    (h : ∀ c, c.a.role = .alice → c.b.role = .bob → (f c).a.role = .alice ∧ (f c).b.role = .bob) :
    Keeps C ρ (Host.setSelf f) := memory _ fun w x y =>
  ⟨⟨x.store,x.staged,x.handle,(h w.ctl x.left x.right).1,(h w.ctl x.left x.right).2⟩,y,trivial⟩

theorem access (f : World → Option (α × World))
    (h : ∀ w a v, Sized C w → f w = some (a,v) → Sized C v ∧ v.handle = w.handle ∧ P a) :
    Yields C ρ (Host.access f) P := fun w x y => sat_access _ (fun a v e => by
  obtain ⟨p,q,r⟩ := h w a v x e
  exact ⟨p,fun r e => by rw [q]; exact y r e,r⟩) x
theorem outer (f : World → Option (α × World))
    (h : ∀ w a v, f w = some (a,v) → v.store = w.store ∧ v.staged = w.staged ∧ v.handle = w.handle ∧
      v.ctl = w.ctl) : Keeps C ρ (Host.access f) := access _ fun w a v x e => by
  obtain ⟨p,q,r,s⟩ := h w a v e
  exact ⟨x.outer p q r s,r,trivial⟩
theorem look (f : World → α) (h : ∀ w, Sized C w → P (f w)) : Yields C ρ (Host.look f) P :=
  access _ fun w _ _ x e => by cases e; exact ⟨x,rfl,h w x⟩
theorem find (f : World → Option α) (h : ∀ w a, Sized C w → f w = some a → P a) :
    Yields C ρ (Host.find f) P := access _ fun w a v x e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨b,hb,rfl,rfl⟩ := e
  exact ⟨x,rfl,h _ _ x hb⟩
theorem row (r : Ref) (P : Store → Prop) (h : ∀ s, StoreSized C r s → P s) : Yields C ρ (Sql.row r) P :=
  find _ fun _ s x e => h s (x.store r s e)
theorem ask (r : Ref) (f : Device → α) (h : ∀ d, DeviceSized C r.role d → P (f d)) :
    Yields C ρ (Sql.ask r f) P := bind (row r _ fun _ x => x) fun _ x => pure _ (h _ x.dev)
theorem exec (r : Ref) (f : Store → Option (α × Store))
    (h : ∀ s a t, StoreSized C r s → f s = some (a,t) → StoreSized C r t ∧ P a) :
    Yields C ρ (Sql.exec r f) P := access _ fun w a v x e => by
  cases hs : w.store r with
  | none => simp [hs] at e
  | some s =>
    simp only [hs,Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨⟨b,t⟩,hf,rfl,rfl⟩ := e
    obtain ⟨p,q⟩ := h s b t (x.store r s hs) hf
    exact ⟨x.put_store r _ fun u hu => by cases hu; exact p,rfl,q⟩
theorem dev (r : Ref) (f : Device → Option (α × Device))
    (h : ∀ d a t, DeviceSized C r.role d → f d = some (a,t) → DeviceSized C r.role t ∧ P a) :
    Yields C ρ (Sql.dev r f) P := exec _ _ fun s a t x e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨⟨b,t⟩,hf,rfl,rfl⟩ := e
  exact ⟨⟨x.role,(h _ _ _ x.dev hf).1⟩,(h _ _ _ x.dev hf).2⟩
theorem setDev (r : Ref) (f : Device → Device) (h : ∀ d, DeviceSized C r.role d → DeviceSized C r.role (f d)) :
    Keeps C ρ (Sql.setDev r f) := dev _ _ fun d _ _ x e => by cases e; exact ⟨h d x,trivial⟩
theorem guarded (r : Ref) (p : Device → Bool) (f : Device → Device)
    (h : ∀ d, DeviceSized C r.role d → DeviceSized C r.role (f d)) :
    Keeps C ρ (Sql.guarded r p f) := dev _ _ fun d _ _ x e => by
  split at e <;> cases e
  · exact ⟨h d x,trivial⟩
  · exact ⟨x,trivial⟩

theorem coin (P : Bytes → Prop) (h : ∀ c, P c) : Yields C ρ Host.coin P := fun _ x y => sat_coin (fun c => ⟨x,y,h c⟩) x
theorem token : Keeps C ρ Host.token := fun _ x y => sat_token (fun _ => ⟨x,y,trivial⟩) x
theorem choice : Keeps C ρ Host.choice := fun _ x y => sat_choice fun _ => ⟨x,y,trivial⟩
theorem ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    Keeps C ρ (ticketTest me other old new count names text) := fun _ x y =>
  sat_ticketTest _ _ _ _ _ _ _ (fun _ => ⟨x,y,trivial⟩) x
theorem need (x : Option α) (h : ∀ a, x = some a → P a) : Yields C ρ (Host.need x) P := fun _ a b =>
  sat_need _ (fun c e => ⟨a,b,h c e⟩) a
theorem loose (x : Loose α) : Keeps C ρ x.need := by
  cases x
  · exact pure _ trivial
  · exact raise
theorem xorB (x y : Bytes) (P : Bytes → Prop) (h : x.length = y.length → P (xorBytes x y)) :
    Yields C ρ (Host.xorB x y) P := fun _ a b => sat_xorB _ _ (fun e => ⟨a,b,h e⟩) a
theorem durable (f : World → World) (h : ∀ w, Sized C w → Sized C (f w)) (k : ∀ w, (f w).handle = w.handle) :
    Keeps C ρ (Host.durable f) := fun w x y =>
  sat_durable _ ⟨h w x,fun r e => by rw [k]; exact y r e,trivial⟩ x (h w x)
theorem replace (f : World → World) (h : ∀ w, Sized C w → Sized C (f w)) (k : ∀ w, (f w).handle = w.handle) :
    Keeps C ρ (Host.replace f) := fun w x y =>
  sat_replace _ ⟨h w x,fun r e => by rw [k]; exact y r e,trivial⟩ x (h w x).lost
theorem edit (f : Policy → Policy) : Keeps C ρ (Policy.edit f) := outer _ fun w a v e => by
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨_,_,_,rfl⟩ := e; exact ⟨rfl,rfl,rfl,rfl⟩
theorem policyGuarded (p : Policy → Bool) (f : Policy → Policy) : Keeps C ρ (Policy.guarded p f) :=
  outer _ fun w a v e => by
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨q,_,e⟩ := e
    split at e <;> cases e <;> exact ⟨rfl,rfl,rfl,rfl⟩
theorem siteEdit (n : Nat) (f : SiteRow → SiteRow) : Keeps C ρ (Site.edit n f) := outer _ fun w a v e => by
  cases e; exact ⟨rfl,rfl,rfl,rfl⟩
theorem spend (n m : Nat) (xs : List Nat) : Keeps C ρ (Site.spend n m xs) := outer _ fun w a v e => by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨s,_,e⟩ := e
  split at e
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨_,_,_,rfl⟩ := e; exact ⟨rfl,rfl,rfl,rfl⟩
  · cases e
theorem addRange (row : SiteRow) : Keeps C ρ (Site.addRange row) := outer _ fun w a v e => by
  split at e
  · cases e; exact ⟨rfl,rfl,rfl,rfl⟩
  · cases e

/-- A loop whose state keeps `I`. -/
theorem each {σ : Type} {I : σ → Prop} (f : σ → β → M σ) (xs : List β)
    (h : ∀ s x, x ∈ xs → I s → Yields C ρ (f s x) I) : ∀ s, I s → Yields C ρ (Host.each f s xs) I := by
  induction xs with
  | nil => exact fun s x => pure _ x
  | cons x xs ih =>
    exact fun s y => bind (h s x (List.mem_cons_self ..) y)
      (ih fun s _ hx => h s _ (List.mem_cons_of_mem _ hx))
theorem each_one {σ : Type} {I : σ → Prop} (f : σ → β → M σ) (s : σ) (x : β) (h : Yields C ρ (f s x) I) :
    Yields C ρ (Host.each f s [x]) I := bind h fun s k => pure s k
theorem mapEach (f : α → M β) (xs : List α) (h : ∀ x ∈ xs, Yields C ρ (f x) Q) :
    Yields C ρ (Host.mapEach f xs) (fun ys => ys.length = xs.length ∧ ∀ y ∈ ys, Q y) := by
  induction xs with
  | nil => exact pure _ ⟨rfl,nofun⟩
  | cons x xs ih =>
    refine bind (h x (List.mem_cons_self ..)) fun y hy =>
      bind (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) fun ys hys => pure _ ⟨by simp [hys.1],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hys.2 z hz

theorem transaction (p : Part) {m : M α} (h : Yields C ρ m P) : Yields C ρ (Host.transaction p m) P :=
  fun w x y => sat_transaction _ _ ((h w x y).mono (fun _ _ z => ⟨z,z.1,x.restore p z.1⟩)
    fun _ z => x.restore p z) x
theorem cleanup {m : M α} {n : M Unit} (h : Yields C ρ m P) (k : Keeps C none n) :
    Yields C ρ (Host.cleanup m n) P := fun w x y =>
  sat_cleanup _ _ ((h w x y).mono (fun _ _ z => z) fun v z =>
    ⟨z,(k v z nofun).mono (fun _ _ z => z.1) fun _ z => z⟩)
theorem attempt {m : M Unit} (h : Keeps C none m) : Keeps C none (Host.attempt m) := fun w x y =>
  sat_attempt _ ((h w x y).mono (fun _ _ z => ⟨z.1,z.2.1,trivial⟩)
    fun _ z => ⟨⟨z,nofun,trivial⟩,z⟩)

/-- Start a pinned run at a world where the handle has the role of its reference. -/
theorem pinned {m : M α} {r : Ref} (h : Yields C (some r) m P) {w : World} (x : Sized C w)
    (e : (w.handle r).role = r.role) : Sat m w (fun a v => Sized C v ∧ Pins none v ∧ P a) (Sized C) :=
  (h w x fun q k => by cases k; exact e).mono (fun _ _ z => ⟨z.1,nofun,z.2.2⟩) fun _ z => z

/-- `Yields` at one world, and back. -/
theorem at_ {m : M α} (h : Yields C ρ m P) {w : World} (x : Sized C w) (y : Pins ρ w) :
    Sat m w (fun a v => Sized C v ∧ Pins ρ v ∧ P a) (Sized C) := h w x y
theorem of {m : M α} (h : ∀ w, Sized C w → Pins ρ w →
    Sat m w (fun a v => Sized C v ∧ Pins ρ v ∧ P a) (Sized C)) : Yields C ρ m P := h

end Yields

attribute [irreducible] Yields

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
