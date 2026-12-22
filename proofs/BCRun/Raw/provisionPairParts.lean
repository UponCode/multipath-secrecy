import BCRun.Duo
import BCRun.Raw.create
import BCRun.Raw.reserve
import BCRun.Raw.start
import BCRun.Raw.rotateWith
import BCRun.AsideOpen

set_option autoImplicit false

/-! Parts of `controller.provision_pair`: the two stores, and the `with` statement over the two new endpoints. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Slot token)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def provisionPair_sc : Scope :=
  ⟨[n!"root", n!"client", n!"purpose", n!"label", n!"limit", n!"starts", n!"sessions", n!"registry", n!"pair", n!"secret", n!"role",
    n!"a", n!"b", n!"pins", n!"marks", n!"db", n!"initial"], [], [], provisionPair_around.imports⟩

/-- `type(s) is not str or not s.strip()`. -/
def blankStr (v : V) : Bool := match v with | .obj (.named _ n) => decide (n = 0) | _ => true

def pairNames_gen (C : Crypto) (k : Nat) (s : St) (a b : Nat) :
    GenOf C .provisionPair 0 [] k s [namedV a, namedV b] (fun v => boolV (blankStr v)) where
  tgt := .name n!"s"
  itr := .tuple (.cons (.name n!"client") (.cons (.name n!"purpose") .nil))
  elt := provisionPair_0_elt
  cx := provisionPair_0_around
  c := provisionPair_0_code
  same := provisionPair_0_same
  code := rfl
  sc := ⟨[dot0, n!"s"], [], [n!"root", n!"client", n!"purpose", n!"label", n!"limit", n!"starts", n!"sessions", n!"registry", n!"pair",
    n!"secret", n!"role", n!"a", n!"b", n!"pins", n!"marks", n!"db", n!"initial"], provisionPair_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"s" (some v), ha.set _, by simp only [bc], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · by_cases h1 : a = 0 <;> simp only [bc, provisionPair_0_elt, ht, blankStr, namedV, h1]
    · by_cases h1 : b = 0 <;> simp only [bc, provisionPair_0_elt, ht, blankStr, namedV, h1]

/-- What Python tests at the beginning and the translation leaves to the surroundings: neither name is empty; the label is not
zero and fits into eight bytes, as the end of the range does; the limits are those of `create`. -/
structure Bootable (client purpose label limit starts sessions : Nat) : Prop where
  client : client ≠ 0
  purpose : purpose ≠ 0
  range : Allots label sessions
  limit : 5 ≤ limit ∧ limit ≤ 9223372036854775807
  first : 5 ≤ starts
  numbers : Allotted label 0 starts sessions

/-- What the function knows of its names after the range is registered. -/
structure PairNames (client purpose label limit starts sessions pair : Nat) (L : PyBC.Env Obj) : Prop where
  root : L n!"root" = some (.obj (.path .root))
  client : L n!"client" = some (namedV client)
  purpose : L n!"purpose" = some (namedV purpose)
  label : L n!"label" = some (labelV label)
  limit : L n!"limit" = some (nat limit)
  starts : L n!"starts" = some (nat starts)
  sessions : L n!"sessions" = some (nat sessions)
  registry : L n!"registry" = some (.obj (.path .site))
  pair : L n!"pair" = some (siteV pair)

/-- The two stores of the first epoch as `create` has left them. -/
structure Stores (label limit starts sessions : Nat) (w0 w : World) : Prop where
  policy : w.policy = w0.policy
  site : w.site = w0.site
  fresh : ∀ r, r = ⟨.alice, 0⟩ ∨ r = ⟨.bob, 0⟩ → ∃ role seed i, w.store r = some (Host.madeStore role seed label limit limit none 0 starts sessions i) ∧
    seed.length = 2272
  numbers : Allotted label 0 starts sessions

theorem create_kwargs (a b c d e : V) :
    (pairUp (interleave [.lit (.str n!"limit"), .lit (.str n!"rotation_starts"), .lit (.str n!"session_cap"), .lit (.str n!"stream"),
      .lit (.str n!"managed")] [a, b, c, d, e])).bind (dictMake []) = some [(.lit (.str n!"limit"), a),
        (.lit (.str n!"rotation_starts"), b), (.lit (.str n!"session_cap"), c), (.lit (.str n!"stream"), d), (.lit (.str n!"managed"), e)] := by
  simp only [interleave, pairUp, dictMake, dictPut, Option.map, Option.bind, bc]

theorem kw_five (x1 x2 x3 x4 x5 : Name) (a b c d e : V) (s : St) (i : Nat)
    (h : s.cell i = some (.dict [(.lit (.str x1), a), (.lit (.str x2), b), (.lit (.str x3), c), (.lit (.str x4), d), (.lit (.str x5), e)])) :
    kwOf s (.obj (.ref i)) = some [(x1, a), (x2, b), (x3, c), (x4, d), (x5, e)] := by
  unfold kwOf; dsimp only; rw [h]; rfl

/-- `secret = token_bytes(..)` and the loop over the two roles. -/
theorem pair_stores (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (L : PyBC.Env Obj)
    (client purpose label limit starts sessions pair : Nat) (N : PairNames client purpose label limit starts sessions pair L)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (ht : s.txns = [])
    (na : ∀ r, w.anchor r = none) (B : q → Bootable client purpose label limit starts sessions) :
    Done (EndsL q [] (Host.coin >>= fun secret => Host.each (fun _ role => do
              Host.create { role := role, index := 0 } role secret label limit starts sessions
              pure ()) () [Role.alice, Role.bob]) w (supply s.env)
      (fun _ fl L' s' w' => fl = .go ∧ PairNames client purpose label limit starts sessions pair L' ∧ Files s'.world w' ∧ s'.txns = [] ∧
        Stores label limit starts sessions w w')
      (fun _ s' w' => Files s'.world w' ∧ s'.txns = []))
      (evalSs (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (takeS 2 (dropS 6 provisionPair_body)) none L s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  simp only [provisionPair_body, dropS, takeS]
  ev [h]
  rcases hc : s.env.coins with _ | ⟨sample, cs⟩
  · go
    raises (.bind_raised (no_coin hc)), ⟨f, ht⟩
  refine Done.stepL (one_coin hc) ?_
  hold R hR
  ev []
  here s1 hs1
  have h1 : s1.mode = .live := by rw [← hs1]; exact h
  have q1 : q → Quiet s1.env := by rw [← hs1]; exact hq
  have f1 : Files s1.world w := by rw [← hs1]; exact f
  have t1 : s1.txns = [] := by rw [← hs1]; exact ht
  have u1 : supply {s.env with coins := cs} = supply s1.env := by rw [← hs1]; rfl
  rw [u1]
  clear hs1 u1 h hq f ht hc
  subst hR
  have B' : q → 5 ≤ limit ∧ limit ≤ 9223372036854775807 ∧ 5 ≤ starts ∧ Allotted label 0 starts sessions :=
    fun x => ⟨(B x).limit.1, (B x).limit.2, (B x).first, (B x).numbers⟩
  simp only [Host.each, tr]
  ev [n1, n4, n5, n6, n7, h1, create_kwargs]
  rw [kw_five n!"limit" n!"rotation_starts" n!"session_cap" n!"stream" n!"managed" (nat limit) (nat starts) (nat sessions) (boolV true)
    (boolV true) _ _ (by simp only [bc])]
  ev []
  here s2 hs2
  have c2 : s2.cell s1.next = some (.iter [strV n!"bob"]) := by rw [← hs2]; simp only [bc]
  have x2 : s1.next < s2.next := by rw [← hs2]; simp only [bc]; omega
  have h2 : s2.mode = .live := by rw [← hs2]; exact h1
  have q2 : q → Quiet s2.env := by rw [← hs2]; exact q1
  have f2 : Files s2.world w := by rw [← hs2]; exact f1
  have t2 : s2.txns = [] := by rw [← hs2]; exact t1
  have u2 : supply s1.env = supply s2.env := by rw [← hs2]; rfl
  generalize s1.next = k at c2 x2 ⊢
  rw [u2]
  clear hs2 u2 h1 q1 f1 t1 s1
  have key := raw_create q C (d + 3) noYield s2 w ⟨.alice, 0⟩ .alice sample label limit starts sessions h2 q2 f2 B'
    (fun _ => na _) (fun j _ => by rw [t2]; rfl)
  rw [t2] at key
  lcall key => fun e => ⟨e.files, e.grow.txns.trans t2⟩
  clear key
  rintro _ s3 _ w3 h3 q3 ⟨rfl, b3, sl, al, i3, -, e3⟩
  have t3 : s3.txns = [] := b3.grow.txns.trans t2
  have c3 : s3.cell k = some (.iter [strV n!"bob"]) := (b3.grow.cells k x2 (by simp)).trans c2
  have x3 := Nat.lt_of_lt_of_le x2 b3.grow.next
  have f3 := b3.files
  have na3 : w3.anchor ⟨.bob, 0⟩ = none := by rw [e3]; simp [Slot.marked, Slot.fill, na, Host.put]
  have st3 : w3.store ⟨.alice, 0⟩ = some (Host.madeStore .alice sample label limit limit none 0 starts sessions i3) := by
    rw [e3]; simp [Slot.marked, Slot.fill, Host.put]
  have pol3 : w3.policy = w.policy ∧ w3.site = w.site := by rw [e3]; exact ⟨rfl, rfl⟩
  clear b3 e3 c2 x2 t2 f2 q2 h2 na s2
  ev [n1, n4, n5, n6, n7, h3, c3, create_kwargs]
  rw [kw_five n!"limit" n!"rotation_starts" n!"session_cap" n!"stream" n!"managed" (nat limit) (nat starts) (nat sessions) (boolV true)
    (boolV true) _ _ (by simp only [bc])]
  ev []
  here s4 hs4
  have c4 : s4.cell k = some (.iter []) := by rw [← hs4]; simp only [bc]
  have x4 : k < s4.next := by rw [← hs4]; simp only [bc]; omega
  have h4 : s4.mode = .live := by rw [← hs4]; exact h3
  have q4 : q → Quiet s4.env := by rw [← hs4]; exact q3
  have f4 : Files s4.world w3 := by rw [← hs4]; exact f3
  have t4 : s4.txns = [] := by rw [← hs4]; exact t3
  have u4 : supply s3.env = supply s4.env := by rw [← hs4]; rfl
  rw [u4]
  clear hs4 u4 h3 q3 f3 t3 c3 x3 s3
  have key := raw_create q C (d + 3) noYield s4 w3 ⟨.bob, 0⟩ .bob sample label limit starts sessions h4 q4 f4 B'
    (fun _ => na3) (fun j _ => by rw [t4]; rfl)
  rw [t4] at key
  lcall key => fun e => ⟨e.files, e.grow.txns.trans t4⟩
  clear key
  rintro _ s5 _ w5 h5 q5 ⟨rfl, b5, -, -, i5, -, e5⟩
  have t5 : s5.txns = [] := b5.grow.txns.trans t4
  have c5 : s5.cell k = some (.iter []) := (b5.grow.cells k x4 (by simp)).trans c4
  ev [h5, c5]
  returns (.pure _), ⟨rfl, ?_, b5.files, t5, ?_⟩
  · constructor <;> (simp only [env_set]; first | assumption | rfl)
  · refine ⟨by rw [e5]; exact pol3.1, by rw [e5]; exact pol3.2, ?_, al⟩
    rintro r (rfl | rfl)
    · exact ⟨.alice, sample, i3, by rw [e5]; simp [Slot.marked, Slot.fill, Host.put, st3], sl⟩
    · exact ⟨.bob, sample, i5, by rw [e5]; simp [Slot.marked, Slot.fill, Host.put], sl⟩
/-- The store of `r` is as `create` has left it. -/
def Untouched (label limit starts sessions : Nat) (r : Ref) (w : World) : Prop :=
  ∃ role seed i, w.store r = some (Host.madeStore role seed label limit limit none 0 starts sessions i) ∧ seed.length = 2272

theorem fresh_rows {q : Prop} {client purpose label limit starts sessions k : Nat} {r : Ref} {w : World}
    (B : q → Bootable client purpose label limit starts sessions) (hk : q → k < 9223372036854775808)
    (h : Untouched label limit starts sessions r w) : q → ∀ z, w.store r = some z → Openable k z := by
  intro x z hz
  obtain ⟨role, seed, i, e, _⟩ := h
  rw [e] at hz
  obtain rfl := (Option.some.inj hz).symm
  have b := B x
  have l0 : label ≠ 0 := b.range.1
  have l1 : label < 18446744073709551616 := b.range.2.1
  have := b.limit
  have := hk x
  refine ⟨?_, ⟨l0, l1⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Host.madeStore, Host.freshDevice] <;> omega

theorem Held.mem {r : Ref} {i : Nat} {a : Adr} {s1 s2 : St} {w1 w2 : World} (k : Held r i a s1 w1) (m : Mem s1 w1 s2 w2) :
    Held r i a s2 w2 := by
  obtain ⟨n, e⟩ := k.ep
  refine k.along (fun l hl => m.grow.cells l ?_ (by simp)) m.grow.next (by rw [m.world]) m.grow.txns
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
  have := k.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
  omega

/-- A new `Core` in the cell `j` and later cells is closed: the older one is as it was. -/
theorem Held.shut {r r' : Ref} {i j : Nat} {a b : Adr} {s2 s3 : St} {w2 w3 : World} (k : Held r i a s2 w2) (ne : r ≠ r')
    (old : ∀ l ∈ i :: a.own, l < j) (b1 : j ≤ b.db) (b2 : j ≤ b.pend) (p : Shut r' b s2 w2 s3 w3) : Held r i a s3 w3 := by
  obtain ⟨n, e⟩ := k.ep
  refine k.along (fun l hl => p.grow.cells l ?_ ?_) p.grow.next (p.others ne) p.grow.txns
  · simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
    have := k.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
    omega
  · have := old l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The `with` statement: two new `Core`s, their identities and their marks. -/
theorem pair_with (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (s : St) (w : World) (L : PyBC.Env Obj)
    (client purpose label limit starts sessions pair : Nat) (N : PairNames client purpose label limit starts sessions pair L)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (ht : s.txns = [])
    (B : q → Bootable client purpose label limit starts sessions) (hk : q → k + 1 < 9223372036854775808)
    (fr : ∀ r, r = ⟨.alice, 0⟩ ∨ r = ⟨.bob, 0⟩ → Untouched label limit starts sessions r w)
    (h_open : ∀ r w1, Untouched label limit starts sessions r w1 → OpensStore q C (d + 1) k r 0 w1) :
    Done (EndsL q [] (Host.withCore ⟨.alice, 0⟩ fun a => Host.withCore ⟨.bob, 0⟩ fun b => do
                let pins ← Host.identities a b label 0
                let marks ← Host.marksOf a b
                pure (pins, marks)) w (supply s.env)
      (fun x fl L' s' w' => fl = .go ∧ (PairNames client purpose label limit starts sessions pair L' ∧
        L' n!"pins" = some (.tup [namedV x.1.1, namedV x.1.2]) ∧ L' n!"marks" = some (.tup [nat x.2.1, nat x.2.2])) ∧
        (q → x.2.1 < 9223372036854775808 ∧ x.2.2 < 9223372036854775808) ∧
        Files s'.world w' ∧ s'.txns = [] ∧ w'.policy = w.policy ∧ w'.site = w.site)
      (fun _ s' w' => Files s'.world w' ∧ s'.txns = []))
      (evalWith (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (withItems (dropS 8 provisionPair_body))
        (evalSs (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (withBody (dropS 8 provisionPair_body)) none) none L s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  obtain ⟨X, hX⟩ : ∃ X, X = evalSs (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (withBody (dropS 8 provisionPair_body)) none :=
    ⟨_, rfl⟩
  rw [← hX]
  simp only [provisionPair_body, dropS, withItems]
  have hl : ∀ t ∈ s.txns, t.1 < s.next := by rw [ht]; exact fun _ h => nomatch h
  rw [← ht]
  refine Done.weaken (with_core (r := ⟨.alice, 0⟩) noYield _ (Newly q ⟨.alice, 0⟩ (k + 1) s w) (open_core q C (d + 1) k noYield s w _ h hq f hl
      (fresh_rows B hk (fr _ (.inl rfl))) (h_open _ _ (fr _ (.inl rfl)))) ?_
    (fun _ (x : (Nat × Nat) × (Nat × Nat)) fl L' s' w' => fl = .go ∧ (PairNames client purpose label limit starts sessions pair L' ∧
        L' n!"pins" = some (.tup [namedV x.1.1, namedV x.1.2]) ∧ L' n!"marks" = some (.tup [nat x.2.1, nat x.2.2])) ∧
        (q → x.2.1 < 9223372036854775808 ∧ x.2.2 < 9223372036854775808) ∧
        Files s'.world w' ∧ s'.txns = [] ∧ w'.policy = w.policy ∧ w'.site = w.site)
    (fun _ _ s' w' => Files s'.world w' ∧ s'.txns = []) ?_) ?_ ?_
  · ev [h, n1, storeV, anchorV]
    rcases call C (d + 1 + 5) .Core_open none noYield _ _ _ with ⟨_ | _, _⟩ <;> rfl
  · intro s1 w1 a m1 q1 h1 i1
    have t1 : s1.txns = [] := i1.opening.grow.txns.trans ht
    have f1 := i1.opening.files
    have on1 := i1.gave.ran.onlyAt (Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Own.coreOpen _ _)
    have fr1 : Untouched label limit starts sessions ⟨.bob, 0⟩ w1 := by
      obtain ⟨role, seed, i, e, l⟩ := fr _ (.inr rfl)
      exact ⟨role, seed, i, (on1.store _ (by simp)).trans e, l⟩
    have old : ∀ l ∈ s.next :: a.own, l < s1.next := by
      obtain ⟨_, e⟩ := h1.ep
      intro l hl
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
      have := h1.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
      omega
    have ka : q → (w1.handle ⟨.alice, 0⟩).mark < 9223372036854775808 := by
      intro x
      obtain ⟨_, i⟩ := i1.isOpen
      obtain ⟨z, z', e1, _, _, _, _, m⟩ := i.store
      have := (fresh_rows B hk (fr _ (.inl rfl)) x z e1).1
      omega
    ev [m1]
    rw [ht, ← t1]
    refine Done.weaken (with_core (r := ⟨.bob, 0⟩) noYield _ (Newly q ⟨.bob, 0⟩ (k + 1) s1 w1) (open_core q C (d + 1) k noYield s1 w1 _ m1 q1 f1
      (by rw [t1]; exact fun _ h => nomatch h) (fresh_rows B hk fr1) (h_open _ _ fr1)) ?_
      (fun b (x : (Nat × Nat) × (Nat × Nat)) fl L' s' w' => (fl = .go ∧ (PairNames client purpose label limit starts sessions pair L' ∧
        L' n!"pins" = some (.tup [namedV x.1.1, namedV x.1.2]) ∧ L' n!"marks" = some (.tup [nat x.2.1, nat x.2.2])) ∧
        (q → x.2.1 < 9223372036854775808 ∧ x.2.2 < 9223372036854775808) ∧
        Files s'.world w' ∧ s'.txns = [] ∧ w'.policy = w.policy ∧ w'.site = w.site) ∧ (s1.next ≤ b.db ∧ s1.next ≤ b.pend) ∧
        Held ⟨.alice, 0⟩ s.next a s' w')
      (fun b _ s' w' => (Files s'.world w' ∧ s'.txns = []) ∧ (s1.next ≤ b.db ∧ s1.next ≤ b.pend) ∧ Held ⟨.alice, 0⟩ s.next a s' w') ?_) ?_ ?_
    · ev [m1, n1, storeV, anchorV]
      rcases call C (d + 1 + 5) .Core_open none noYield _ _ _ with ⟨_ | _, _⟩ <;> rfl
    · intro s2 w2 b m2 q2 h2 i2
      have t2 : s2.txns = [] := i2.opening.grow.txns.trans t1
      have f2 := i2.opening.files
      have a2 := h1.opening (by simp) i2.opening
      have bb : s1.next ≤ b.db ∧ s1.next ≤ b.pend := by
        obtain ⟨_, i⟩ := i2.isOpen
        have := i.db; have := i.pend
        simp only [St.alloc] at *
        omega
      ev [m2]
      subst hX
      simp only [provisionPair_body, dropS, withBody]
      have kb : q → (w2.handle ⟨.bob, 0⟩).mark < 9223372036854775808 := by
        intro x
        obtain ⟨_, i⟩ := i2.isOpen
        obtain ⟨z, z', e1, _, _, _, _, m⟩ := i.store
        have := (fresh_rows B hk fr1 x z e1).1
        omega
      have ka2 : (w2.handle ⟨.alice, 0⟩).mark = (w1.handle ⟨.alice, 0⟩).mark := by rw [i2.opening.others _ (by simp)]
      rw [← ka2] at ka
      have po2 : w2.policy = w.policy ∧ w2.site = w.site :=
        ⟨i2.alike.policy.trans i1.alike.policy, i2.alike.site.trans i1.alike.site⟩
      obtain ⟨na, ea⟩ := a2.ep
      obtain ⟨nb, eb⟩ := h2.ep
      ev [m2, n4]
      rw [t1, ← t2]
      lcall raw_identities q C (d + 5) noYield s2 w2 m2 q2 _ _ a b _ _ na nb a2.co h2.co ea eb label 0 =>
        fun e => ⟨h2.mem e, ⟨by rw [e.world, e.files]; exact f2, e.grow.txns⟩, bb, a2.mem e⟩
      rintro _ s3 x3 w3 m3 q3 ⟨rfl, e3⟩
      obtain rfl := e3.world
      have t3 := e3.grow.txns
      have a3 := a2.mem e3
      have h3 := h2.mem e3
      obtain ⟨na, ea⟩ := a3.ep
      obtain ⟨nb, eb⟩ := h3.ep
      ev [m3]
      rw [← t3]
      lcall raw_marksOf q C (d + 5) noYield s3 w3 m3 q3 _ _ a b _ _ na nb a3.co h3.co ea eb => fun e => e.elim
      rintro _ s4 _ w4 m4 q4 ⟨rfl, rfl, rfl, rfl⟩
      ev [m4]
      returns (.pure _), ⟨h3, ⟨rfl, ⟨?_, by simp only [env_set]; rfl, by simp only [env_set]; rfl⟩, fun x => ⟨ka x, kb x⟩,
        by rw [e3.files]; exact f2, rfl, po2⟩, bb, a3⟩
      constructor <;> (simp only [env_set]; first | assumption | rfl)
    · rintro _ fl L' s3 w3 ⟨b, s2, w2, ⟨⟨rfl, nm, sm, f2, t2, po, si⟩, bb, a2⟩, sh⟩
      exact ⟨a2.shut (by simp) old bb.1 bb.2 sh, rfl, nm, sm, sh.files f2, sh.grow.txns.trans (t2.trans t1.symm), sh.alike.policy.trans po, sh.alike.site.trans si⟩
    · rintro L' s3 w3 (⟨-, o, al⟩ | ⟨b, s2, w2, ⟨⟨f2, t2⟩, bb, a2⟩, sh⟩)
      · exact ⟨h1.opening (by simp) o, o.files, o.grow.txns⟩
      · exact ⟨a2.shut (by simp) old bb.1 bb.2 sh, sh.files f2, sh.grow.txns.trans (t2.trans t1.symm)⟩
  · rintro _ fl L' s3 w3 ⟨a, s2, w2, ⟨rfl, nm, sm, f2, t2, po, si⟩, sh⟩
    exact ⟨rfl, nm, sm, sh.files f2, sh.grow.txns.trans (t2.trans ht.symm), sh.alike.policy.trans po, sh.alike.site.trans si⟩
  · rintro L' s3 w3 (⟨-, o, al⟩ | ⟨a, s2, w2, ⟨f2, t2⟩, sh⟩)
    · exact ⟨o.files, o.grow.txns⟩
    · exact ⟨sh.files f2, sh.grow.txns.trans (t2.trans ht.symm)⟩
end BCRun
