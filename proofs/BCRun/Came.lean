import BCRun.Duo
import BCRun.Final.Firm
import BCRun.Raw.coreOpen
import BCRun.Raw.offerRotation
import BCRun.Raw.takeRotation
import BCRun.Raw.activate

set_option autoImplicit false

/-!
`offer` and `rotate` call methods whose theorems have conditions about files of the next epoch in the middle of the command.
Such a condition is asked for the worlds that the command has reached when it makes the call, and for no other: `Turn` lists the
calls that have returned before it, in the order of the program and with what they have returned. `Came` forgets the order
and the results: `n` pieces in any order. A bound for every piece gives one for `Came`, and `Turn.came` carries it over.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request Bytes Part Store Alike)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- Some run of `t` leads from `w` to `w'`. -/
def Ran {α : Type} (q : Prop) (t : HM α) (w w' : World) : Prop := ∃ u r u', Runs q t w u r w' u'

theorem Ends.ran {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St}
    (h : Ends q txns t w u K E out) :
    Ends q txns t w u (fun x v s w' => K x v s w' ∧ Ran q t w w') (fun s w' => E s w' ∧ Ran q t w w') out := by
  rcases out with ⟨v | v, s⟩
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | h
    · exact .inl ⟨m, qu, x, w1, r, e, _, _, _, r⟩
    · exact .inr h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, _, _, _, r⟩

/-- `t` has returned `x`, and has led from `w` to `w'`. -/
def Gave {α : Type} (q : Prop) (t : HM α) (x : α) (w w' : World) : Prop := ∃ u u', Runs q t w u (.ok x) w' u'
theorem Gave.ran {α : Type} {q : Prop} {t : HM α} {x : α} {w w' : World} (h : Gave q t x w w') : Ran q t w w' := by
  obtain ⟨u, u', h⟩ := h; exact ⟨u, _, u', h⟩

theorem Ends.gave {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → B → St → World → Prop} {E : St → World → Prop} {out : Except V B × St}
    (h : Ends q txns t w u K E out) : Ends q txns t w u (fun x v s w' => K x v s w' ∧ Gave q t x w w') E out := by
  rcases out with ⟨v | v, s⟩
  · exact h
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨m, qu, x, w1, r, e, _, _, r⟩

/-- The steps of `offer` and `rotate` that change files. `a`, `b`: the endpoints of the controller; `l`, `r`: the next ones. -/
inductive Piece (C : Crypto) (a b l r : Ref) : {α : Type} → HM α → Prop
  | authorize (req : Loose Request) : Piece C a b l r (Host.Controller.authorize req)
  | record : Piece C a b l r (Host.Endpoint.step a (Host.Sql.ask a Host.Device.record))
  | offer : Piece C a b l r (Host.Core.offerRotation C a l)
  | status (x : Ref) (h : x = b ∨ x = l ∨ x = r) : Piece C a b l r (Host.Core.status x)
  | prepare : Piece C a b l r (Host.Core.prepareRotation b)
  | take (ticket : Bytes) : Piece C a b l r (Host.Core.takeRotation C b ticket r)
  | open_ (x : Ref) (h : x = l ∨ x = r) : Piece C a b l r (Host.Core.open x 0)
  | activate (receipt : Bytes) (old : Nat) : Piece C a b l r (Host.Core.activate C l receipt old)
  | resume (session generation : Nat) : Piece C a b l r (Host.Core.resume r session generation)

/-- `n` steps lead from `w` to `w'`. -/
inductive Came (q : Prop) (C : Crypto) (a b l r : Ref) : Nat → World → World → Prop
  | refl (w : World) : Came q C a b l r 0 w w
  | step {n : Nat} {w w1 w2 : World} {α : Type} {t : HM α} (h : Came q C a b l r n w w1) (p : Piece C a b l r t) (k : Ran q t w1 w2) :
      Came q C a b l r (n + 1) w w2

/-- How far `rotate` has come: `authorize` has returned; the record has been read, with this document; Alice has handed out the
ticket; Bob is ready for it; Bob has taken it. -/
inductive Stage where
  | asked | read (ticket : Bytes) | offered (ticket : Bytes) | ready (ticket : Bytes) | taken

/-- `rotate`, begun at `w`, is at this stage at `w'`. Every call before it has returned, and with the result that the program asks for. -/
inductive Turn (q : Prop) (C : Crypto) (req : Loose Request) (a b l r : Ref) (w : World) : Stage → World → Prop
  | asked {w1 : World} (k : Gave q (Host.Controller.authorize req) () w w1) : Turn q C req a b l r w .asked w1
  | read {w1 w2 : World} {z : Host.Handover} (h : Turn q C req a b l r w .asked w1)
      (k : Gave q (Host.Endpoint.step a (Host.Sql.ask a Host.Device.record)) (some z) w1 w2) (e : z.issuer = true) :
      Turn q C req a b l r w (.read z.document) w2
  | offered {w1 w2 : World} {t : Bytes} {x : Host.Answer} (h : Turn q C req a b l r w (.read t) w1)
      (k : Gave q (Host.Core.offerRotation C a l) (some x) w1 w2) (e : x.state = .handedOut) : Turn q C req a b l r w (.offered t) w2
  | waits {w1 w2 : World} {t : Bytes} {i : Host.Status} (h : Turn q C req a b l r w (.offered t) w1)
      (k : Gave q (Host.Core.status b) i w1 w2) (e : i.state ≠ .open) : Turn q C req a b l r w (.ready t) w2
  | freezes {w1 w2 w3 : World} {t : Bytes} {i : Host.Status} (h : Turn q C req a b l r w (.offered t) w1)
      (k : Gave q (Host.Core.status b) i w1 w2) (e : i.state = .open) (k' : Gave q (Host.Core.prepareRotation b) () w2 w3) :
      Turn q C req a b l r w (.ready t) w3
  | taken {w1 w2 : World} {t : Bytes} {x : Host.Answer} (h : Turn q C req a b l r w (.ready t) w1)
      (k : Gave q (Host.Core.takeRotation C b t r) x w1 w2) (e : x.state = .taken) : Turn q C req a b l r w .taken w2

/-- Pieces up to a stage. -/
def Stage.pieces : Stage → Nat
  | .asked => 1 | .read _ => 2 | .offered _ => 3 | .ready _ => 5 | .taken => 6
theorem Turn.came {q : Prop} {C : Crypto} {req : Loose Request} {a b l r : Ref} {w w1 : World} {p : Stage}
    (h : Turn q C req a b l r w p w1) : ∃ n, n ≤ p.pieces ∧ Came q C a b l r n w w1 := by
  induction h with
  | asked k => exact ⟨1, Nat.le_refl _, .step (.refl w) (.authorize req) k.ran⟩
  | read _ k _ ih => obtain ⟨n, l, g⟩ := ih; exact ⟨n + 1, Nat.succ_le_succ l, g.step .record k.ran⟩
  | offered _ k _ ih => obtain ⟨n, l, g⟩ := ih; exact ⟨n + 1, Nat.succ_le_succ l, g.step .offer k.ran⟩
  | waits _ k _ ih => obtain ⟨n, l, g⟩ := ih; exact ⟨n + 1, Nat.succ_le_succ (Nat.le_succ_of_le l), g.step (.status _ (.inl rfl)) k.ran⟩
  | freezes _ k _ k' ih =>
    obtain ⟨n, l, g⟩ := ih
    exact ⟨n + 2, Nat.succ_le_succ (Nat.succ_le_succ l), (g.step (.status _ (.inl rfl)) k.ran).step .prepare k'.ran⟩
  | taken _ k _ ih => obtain ⟨n, l, g⟩ := ih; exact ⟨n + 1, Nat.succ_le_succ l, g.step (.take _) k.ran⟩

/-! ### The callees that belong to the endpoint -/

/-- `Endpoint.hand_over`, as `Core.offer_rotation` asks for it: `m0` steps. -/
def HandsOver (q : Prop) (C : Crypto) (d m0 : Nat) (r : Ref) (a : Adr) (p : Ref) (w : World) : Prop :=
  ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
    Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
    (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
    Ends q s1.txns (Host.Endpoint.handOver C r p) w1 (supply s1.env) (fun x v s' w' => OptAnswerV s1 s' x v ∧ PostM m0 r a m s1 w1 s' w')
      (fun s' w' => PostM m0 r a m s1 w1 s' w')
      (call C (d + 4) .Endpoint_handOver none y [.obj (.ref a.obj), storeV p, anchorV p, boolV false] [] s1)

/-- `Endpoint.take_over`, as `Core.take_rotation` asks for it: `m0` steps. -/
def TakesOver (q : Prop) (C : Crypto) (d m0 : Nat) (r : Ref) (a : Adr) (ticket : Bytes) (p : Ref) (w : World) : Prop :=
  ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
    Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
    (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
    Ends q s1.txns (Host.Endpoint.takeOver C r ticket p) w1 (supply s1.env) (fun x v s' w' => AnswerV s1 s' x v ∧ PostM m0 r a m s1 w1 s' w')
      (fun s' w' => PostM m0 r a m s1 w1 s' w')
      (call C (d + 4) .Endpoint_takeOver none y [.obj (.ref a.obj), bytesV ticket, storeV p, anchorV p] [] s1)

/-- `Endpoint.open_with_receipt`, as `Core.activate` asks for it: `m0` steps. -/
def Unlocks (q : Prop) (C : Crypto) (d m0 : Nat) (r : Ref) (a : Adr) (receipt : Bytes) (previous : Nat) (w : World) : Prop :=
  ∀ (y : Yield) (s1 : St) (w1 : World) (m : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w1 →
    Ep s1 w1 r a m → s1.txns.lookup a.db = none → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
    (q → (w1.handle r).mark + m0 < 9223372036854775808) → OnlyRead r w w1 →
    Ends q s1.txns (Host.Endpoint.openWithReceipt C r receipt previous) w1 (supply s1.env)
      (fun x v s' w' => Reports s1 s' (receiptWordV x) v (fun _ => True) ∧ PostM m0 r a m s1 w1 s' w')
      (fun s' w' => PostM m0 r a m s1 w1 s' w')
      (call C (d + 4) .Endpoint_openWithReceipt none y [.obj (.ref a.obj), bytesV receipt, labelV previous] [] s1)

/-- `Endpoint.__init__`, as `Core.__init__` asks for it: `k` steps. -/
def OpensStore (q : Prop) (C : Crypto) (d k : Nat) (r : Ref) (minimum : Nat) (w : World) : Prop :=
  ∀ (y : Yield) (s1 : St) (i : Nat), s1.mode = .live → (q → Quiet s1.env) → Files s1.world w →
    s1.cell i = some (.inst .Store []) → i < s1.next → (∀ j, s1.next ≤ j → s1.txns.lookup j = none) →
    Ends q s1.txns (Host.Endpoint.open r minimum) w (supply s1.env)
      (fun _ v s' w' => v = noneV ∧ Opening r i s1 w s' w' ∧ ∃ a n, a.obj = i ∧ IsOpen q r k s1 w s' w' a n)
      (fun s' w' => Opening r i s1 w s' w')
      (call C (d + 4) .Endpoint_open none y [.obj (.ref i), storeV r, anchorV r, nat minimum] [] s1)

/-- What Python tests in a store that it opens (`Core.__init__`), and room for `k` steps. -/
def Openable (k : Nat) (z : Store) : Prop :=
  z.mark + k < 9223372036854775808 ∧ (z.dev.label ≠ 0 ∧ z.dev.label < 18446744073709551616) ∧
    (1 ≤ z.dev.checkCap ∧ z.dev.checkCap ≤ 9223372036854775807) ∧ 1 ≤ z.dev.answerCap ∧ z.dev.answerCap ≤ 9223372036854775807

/-- What a constructor leaves that has returned. -/
structure Newly (q : Prop) (r : Ref) (k : Nat) (s : St) (w : World) (a : Adr) (s' : St) (w' : World) : Prop where
  opening : Opening r s.next (s.alloc (.inst .Core [])) w s' w'
  alike : Alike w w'
  isOpen : ∃ n, IsOpen q r k (s.alloc (.inst .Core [])) w s' w' a n
  gave : Gave q (Host.Core.open r 0) () w w'
  obj : s.next < a.obj
  marked : 1 ≤ (w'.handle r).mark

theorem lookup_new {s : St} (hl : ∀ t ∈ s.txns, t.1 < s.next) (j : Nat) (h : s.next ≤ j) : s.txns.lookup j = none := by
  induction hs : s.txns with
  | nil => rfl
  | cons t ts ih =>
    have : ∀ (l : List (Nat × Part × World)), (∀ t ∈ l, t.1 < s.next) → l.lookup j = none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons t ts ih =>
        intro k
        have : j ≠ t.1 := by have := k t (by simp); omega
        rw [List.lookup_cons, show (j == t.1) = false from by simpa using this]
        exact ih fun t h => k t (by simp [h])
    rw [← hs]; exact this _ hl

/-- `Core(store, anchor)`: the call of the constructor on the new object. -/
theorem open_core (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hl : ∀ t ∈ s.txns, t.1 < s.next)
    (hz : q → ∀ z, w.store r = some z → Openable (k + 1) z) (h_open : OpensStore q C d k r 0 w) :
    Ends q s.txns (Host.Core.open r 0) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ ∃ a, Held r s.next a s' w' ∧ Newly q r (k + 1) s w a s' w')
      (fun s' w' => Opening r s.next (s.alloc (.inst .Core [])) w s' w' ∧ Alike w w')
      (call C (d + 5) .Core_open none y [.obj (.ref s.next), storeV r, anchorV r, nat 0] [] (s.alloc (.inst .Core []))) := by
  have t := ((raw_coreOpen q C d y (s.alloc (.inst .Core [])) w r s.next 0 k h hq f (by simp only [bc]) (Nat.lt_succ_self _)
    (fun j k => lookup_new hl j (Nat.le_of_succ_le k)) (fun x z e => (hz x z e).1) (fun x z e => (hz x z e).2) h_open).alike
      (Host.In.coreOpen _ _)).gave.after fun _ _ _ => open_marked
  refine t.imp (fun _ v s' w' => ?_) fun s' w' e => e
  rintro ⟨⟨⟨⟨rfl, o, a, n, co, is, fresh⟩, al⟩, ran⟩, mk⟩
  exact ⟨rfl, a, ⟨co, ⟨n, is.ep⟩, by rw [o.grow.txns]; exact lookup_new hl _ (Nat.le_of_succ_le is.db)⟩, o, al, ⟨n, is⟩, ran, fresh, mk⟩
end BCRun
