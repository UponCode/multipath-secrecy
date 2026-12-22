import BCRun.Rough
import BCRun.Stmt
import BCRun.Raw.floor
import BCRun.Raw.history
import BCRun.Raw.witness
import BCRun.Raw.identities
import BCRun.Raw.publish

set_option autoImplicit false

/-! `controller.Controller.__init__` after the tests of the arguments, from the last statement to the first. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def ctlOpen_sc : Scope :=
  ⟨[n!"self", n!"root", n!"pair", n!"registry", n!"saved", n!"_", n!"depth", n!"serial", n!"revoked", n!"label", n!"left", n!"right",
    n!"marks", n!"exc"], [], [], Controller_open_around.imports⟩

/-- What `__init__` does with the two open endpoints. -/
def openEnd (pair : Nat) (p : Host.Policy) : HM Unit := do
  let t11 ← Host.self? Host.Control.a
  let t12 ← Host.self? Host.Control.b
  let t13 ← Host.identities t11 t12 p.label p.epoch
  if (decide (t13 ≠ (p.left, p.right))) then do
    Host.raise
  else do
    Host.setSelf fun c => {c with pair := pair, depth := p.epoch}
    let _ ← Host.Controller.publish p.serial []
    pure ()

def openSecond (pair : Nat) (p : Host.Policy) : HM Unit := do
  let t10 ← (do Host.Core.open ⟨.bob, p.epoch⟩ p.receiver; pure (Ref.mk .bob p.epoch))
  Host.setSelf fun c => {c with b := t10}
  openEnd pair p

/-- The two endpoints of the epoch are opened, each with the mark of the checkpoint as its lower bound. -/
def openCores (pair : Nat) (p : Host.Policy) : HM Unit := do
  let t9 ← (do Host.Core.open ⟨.alice, p.epoch⟩ p.sender; pure (Ref.mk .alice p.epoch))
  Host.setSelf fun c => {c with a := t9}
  openSecond pair p

/-- `__init__` for a pair that is not revoked, after the tests. -/
def openClaim (pair : Nat) (p : Host.Policy) : HM Unit := do
  Host.setSelf fun c => {c with label := p.label}
  let t7 ← Host.token
  Host.setSelf fun c => {c with owner := t7}
  Host.setSelf fun c => {c with disabled := false}
  let t8 ← (do let o ← Host.self? Host.Control.owner; let h ← Host.Controller.history; let s ← Host.witness pair p.epoch p.serial (p.sender, p.receiver) false false o true h 0 [] none; Host.need s)
  Host.setSelf fun c => {c with stamp := t8}
  openCores pair p

/-- What the constructor leaves behind: the object in the cell `o` represents the controller, no other cell of the caller has
changed, and neither endpoint has loaded foreign data keys. -/
structure Made (q : Prop) (o : Nat) (s0 s : St) (w : World) : Prop where
  ct : ∃ c na nb, c.obj = o ∧ Ct s w c na nb ∧ c.a.loaded = 0 ∧ c.b.loaded = 0
  files : Files s.world w
  grow : Grow [o] s0 s
  sound : q → Sound w

/-- The names of `__init__` after the row of the policy has been read. -/
structure OpenNames (o pair : Nat) (x : Host.Policy) (L : PyBC.Env Obj) : Prop where
  self : L n!"self" = some (.obj (.ref o))
  pair : L n!"pair" = some (.obj (.named true pair))
  depth : L n!"depth" = some (.lit (.int x.epoch))
  serial : L n!"serial" = some (.lit (.int x.serial))
  label : L n!"label" = some (.lit (.bytes (encB (labelBytes x.label))))
  left : L n!"left" = some (.obj (.named false x.left))
  right : L n!"right" = some (.obj (.named false x.right))
  marks : L n!"marks" = some (.tup [.lit (.int x.sender), .lit (.int x.receiver)])

/-- The world of the translation while the object is built. -/
structure Setup (x : Host.Policy) (ow st : Nat) (w : World) : Prop where
  policy : w.policy = some x
  label : w.ctl.label = x.label
  owner : w.ctl.owner = ow
  drawn : ow ≠ 0
  enabled : w.ctl.disabled = false
  stamp : w.ctl.stamp = st

section
variable {s0 s : St} {w : World} {o p : Nat} {x : Host.Policy}

theorem open_end (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair owner stamp i j : Nat) (a b : Adr) (B : Rough s0 o p (fields2 p (.obj (.ref i)) (.obj (.ref j)) x.label owner stamp) s w)
    (S' : Setup x owner stamp w) (wa : w.ctl.a = ⟨.alice, x.epoch⟩) (wb : w.ctl.b = ⟨.bob, x.epoch⟩)
    (hx : Held ⟨.alice, x.epoch⟩ i a s w) (hy : Held ⟨.bob, x.epoch⟩ j b s w) (la : a.loaded = 0) (lb : b.loaded = 0)
    (apart : (o :: p :: (i :: a.own) ++ (j :: b.own)).Nodup) (hs : q → Sound w)
    (hb : q → RowFits x.epoch x.serial (w.handle ⟨.alice, x.epoch⟩).mark (w.handle ⟨.bob, x.epoch⟩).mark)
    (L : PyBC.Env Obj) (l : OpenNames o pair x L) :
    Done (EndsL q s0.txns (openEnd pair x) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (dropS 14 (tryBody (dropS 3 Controller_open_body))) none L s) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := l
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  obtain ⟨na, ea⟩ := hx.ep
  obtain ⟨nb, eb⟩ := hy.ep
  have t0 := B.grow.txns
  unfold openEnd
  simp only [Controller_open_body, dropS, tryBody, tr]
  go
  have ids := raw_identities q C (d + 4) noYield s w h hq _ _ a b i j na nb hx.co hy.co ea eb x.label x.epoch
  simp only [labelV_eq, nat] at ids
  have both : ∀ {s1 : St} {w1 : World}, Mem s w s1 w1 → Rough s0 o p (fields2 p (.obj (.ref i)) (.obj (.ref j)) x.label owner stamp) s1 w1 ∧
      Held ⟨.alice, x.epoch⟩ i a s1 w1 ∧ Held ⟨.bob, x.epoch⟩ j b s1 w1 := fun e => by
    obtain rfl := e.world
    exact ⟨B.step e.grow (by rw [e.files]; exact B.files), hx.grow e.grow (by simp) rfl, hy.grow e.grow (by simp) rfl⟩
  lcall ids => fun e => ⟨l1, (both e).1.torn0 rfl rfl (both e).2.1.half (both e).2.2.half apart⟩
  rintro _ s1 pins w1 m1 q1 ⟨rfl, p1⟩
  obtain ⟨B1, hx1, hy1⟩ := both p1
  obtain rfl := p1.world
  obtain ⟨n1, D1⟩ := B1.desk
  have h2 := D1.obj
  clear both B D h1 ids ea eb hx hy t0 h hq p1
  have t0 := B1.grow.txns
  by_cases e : pins = (x.left, x.right)
  rotate_left
  · have out := B1.torn0 rfl rfl hx1.half hy1.half apart
    by_cases e1 : pins.1 = x.left
    · have e2 : ¬ pins.2 = x.right := fun k => e (Prod.ext e1 k)
      go
      exact Ends.exc rfl m1 q1 (isExc _ _) .raise ⟨l1, out⟩
    · go
      exact Ends.exc rfl m1 q1 (isExc _ _) .raise ⟨l1, out⟩
  · subst e
    go
    refine Done.stepL .memory ?_
    at_call S hS W hW
    have fs : setField n!"_depth" (.lit (.int x.epoch)) (setField n!"_pair" (.obj (.named true pair))
        (fields2 p (.obj (.ref i)) (.obj (.ref j)) x.label owner stamp)) = ctFields W.ctl ⟨o, p, i, j, a, b⟩ := by
      rw [← hW]
      unfold ctFields
      simp only [S'.label, S'.owner, S'.enabled, S'.stamp]
      rfl
    rw [fs] at hS
    have g : Grow [o] s1 S := by rw [← hS]; exact (Grow.refl _ _).setCell _ _ (.inr (by simp))
    have hh : W.handle = w1.handle := by rw [← hW]
    have B2 : Rough s0 o p (ctFields W.ctl ⟨o, p, i, j, a, b⟩) S W := by
      rw [← hS]; exact B1.set rfl (by rw [← hW]; exact B1.files.setCtl _)
    have nd := apart
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd
    have hx2 := hx1.grow (w1 := W) g (fun l k e => by simp only [List.mem_singleton] at e; subst e; simp only [List.mem_cons] at k; rcases k with k | k <;> simp_all) (by rw [hh])
    have hy2 := hy1.grow (w1 := W) g (fun l k e => by simp only [List.mem_singleton] at e; subst e; simp only [List.mem_cons] at k; rcases k with k | k <;> simp_all) (by rw [hh])
    have mS : S.mode = .live := by rw [← hS]; exact m1
    have qS : q → Quiet S.env := by rw [← hS]; exact q1
    have uS : supply s1.env = supply S.env := by rw [← hS]; rfl
    have ea : W.ctl.a = ⟨.alice, x.epoch⟩ := by rw [← hW]; exact wa
    have eb : W.ctl.b = ⟨.bob, x.epoch⟩ := by rw [← hW]; exact wb
    have ed : W.ctl.depth = x.epoch := by rw [← hW]
    have ow : W.ctl.owner ≠ 0 := by rw [← hW]; show w1.ctl.owner ≠ 0; rw [S'.owner]; exact S'.drawn
    have hs : q → Sound W := by rw [← hW]; exact hs
    clear hS hW B1 hx1 hy1 fs g m1 q1 h2 D1
    obtain ⟨n2, D2⟩ := B2.desk
    obtain ⟨na, hna⟩ := hx2.ep
    obtain ⟨nb, hnb⟩ := hy2.ep
    have hc : Ct S W ⟨o, p, i, j, a, b⟩ na nb :=
      ⟨⟨n2, D2.obj, D2.conn, D2.obj_lt, D2.pol_lt, fun e => by simp_all, ow⟩, hx2.co, hy2.co, by rw [ea]; exact hna, by rw [eb]; exact hnb,
        by rw [ea, ed], by rw [eb, ed], by
          have perm : (o :: p :: (i :: a.own) ++ (j :: b.own)).Perm (CAdr.own ⟨o, p, i, j, a, b⟩) := by
            have e : CAdr.own ⟨o, p, i, j, a, b⟩ = o :: p :: i :: j :: (a.own ++ b.own) := by simp [CAdr.own]
            rw [e]
            simp only [List.cons_append]
            exact ((List.perm_middle.cons _).cons _).cons _
          exact perm.nodup_iff.mp apart⟩
    have pub := raw_publish q C (d + 1) noYield S W mS qS B2.files B2.under _ na nb hc (B2.lookup p B2.new) x.serial [] hs
      (fun k => ⟨by rw [ea, eb, ed, hh]; exact hb k, fun _ h => by cases h⟩)
    have t2 := B2.grow.txns
    rw [uS]
    simp only [nat, List.map_nil] at pub
    have torn : ∀ {s1 : St} {w1 : World}, PostP ⟨o, p, i, j, a, b⟩ S W s1 w1 → Unfinished o s0.txns s1 w1 := fun {s1 w1} e => by
      have t3 : s1.txns = s0.txns := e.grow.txns.trans t2
      have k := (hc.paper e).torn e.files (by rw [e.grow.txns]; exact B2.lookup p B2.new) (by rw [e.grow.txns]; exact hx2.idle)
        (by rw [e.grow.txns]; exact hy2.idle)
      rw [t3] at k
      exact k
    lcall pub => fun e => ⟨l1, torn e⟩
    rintro _ s3 _ w3 m3 q3 ⟨rfl, p3⟩
    go
    exact .ret rfl m3 q3 (.pure _) ⟨rfl, ⟨_, na, nb, rfl, hc.paper p3, la, lb⟩, p3.files,
      B2.grow.later p3.grow (by have := B2.new; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), fun k => p3.sound (hs k)⟩

/-- `Endpoint.__init__` for both endpoints, in the worlds in which `__init__` comes to it: `w` for the first one, and for the
second one what the first one has left. `k` bounds the steps of one constructor. -/
structure Boots (q : Prop) (C : Crypto) (d k : Nat) (x : Host.Policy) (w : World) : Prop where
  first : OpensStore q C d k ⟨.alice, x.epoch⟩ x.sender w
  fits1 : q → ∀ z, w.store ⟨.alice, x.epoch⟩ = some z → Openable (k + 1) z
  second : ∀ w1 w2 : World, Gave q (Host.Core.open ⟨.alice, x.epoch⟩ x.sender) () w w1 → w2 = {w1 with ctl := w2.ctl} →
    OpensStore q C d k ⟨.bob, x.epoch⟩ x.receiver w2
  fits2 : q → ∀ w1 w2 : World, Gave q (Host.Core.open ⟨.alice, x.epoch⟩ x.sender) () w w1 → w2 = {w1 with ctl := w2.ctl} →
    ∀ z, w2.store ⟨.bob, x.epoch⟩ = some z → Openable (k + 1) z

@[bc] theorem minimum_kw (n : Nat) : (pairUp (interleave [(.lit (.str n!"minimum") : V)] [.lit (.int n)])).bind (dictMake []) =
    some [(.lit (.str n!"minimum"), .lit (.int n))] := by rfl

@[bc] theorem minimum_kwOf (s : St) (n : Nat) : kwOf (s.alloc (.dict [(.lit (.str n!"minimum"), .lit (.int n))])) (.obj (.ref s.next)) =
    some [(n!"minimum", .lit (.int n))] := by
  unfold kwOf
  simp only [bc]
  rfl

theorem open_second (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair owner stamp i : Nat) (a : Adr) (B : Rough s0 o p (fields2 p (.obj (.ref i)) noneV x.label owner stamp) s w)
    (S' : Setup x owner stamp w) (wa : w.ctl.a = ⟨.alice, x.epoch⟩) (hx : Held ⟨.alice, x.epoch⟩ i a s w) (la : a.loaded = 0)
    (apart : (o :: p :: (i :: a.own)).Nodup) (hs : q → Sound w)
    (small : q → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808 ∧ (w.handle ⟨.alice, x.epoch⟩).mark < 9223372036854775808)
    (fits : q → ∀ z, w.store ⟨.bob, x.epoch⟩ = some z → Openable (k + 1) z) (h_open : OpensStore q C d k ⟨.bob, x.epoch⟩ x.receiver w)
    (L : PyBC.Env Obj) (l : OpenNames o pair x L) :
    Done (EndsL q s0.txns (openSecond pair x) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (dropS 13 (tryBody (dropS 3 Controller_open_body))) none L s) := by
  have l0 := l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := l
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  have t0 := B.grow.txns
  have lo := D.obj_lt
  unfold openSecond
  simp only [Controller_open_body, dropS, tryBody, tr]
  ev []
  hold T hT
  go
  generalize hS : s.alloc (.dict [(.lit (.str n!"minimum"), .lit (.int x.receiver))]) = s1
  have nx : s.next + 1 = s1.next := by rw [← hS]; rfl
  have g1 : Grow [] s s1 := by rw [← hS]; exact Grow.alloc (.refl _ _) _
  have B1 := B.step g1 (w1 := w) (by rw [← hS]; exact B.files)
  have m1 : s1.mode = .live := by rw [← hS]; exact h
  have q1 : q → Quiet s1.env := by rw [← hS]; exact hq
  have u1 : supply s.env = supply s1.env := by rw [← hS]; rfl
  have hx1 := hx.grow g1 (by simp) (w1 := w) rfl
  have t1 := B1.grow.txns
  rw [nx, u1]
  clear hS nx g1 B hx h1 D lo h hq u1 t0
  have co := open_core_min q C d k noYield s1 w ⟨.bob, x.epoch⟩ x.receiver m1 q1 B1.files B1.under fits h_open
  simp only [storeV, anchorV, nat] at co
  have o1 : o < s1.next := by obtain ⟨_, D1⟩ := B1.desk; exact D1.obj_lt
  have p1 : p < s1.next := by obtain ⟨_, D1⟩ := B1.desk; exact D1.pol_lt
  lcall co => fun e => ⟨l1, (B1.opening e.1).torn0 rfl rfl (hx1.opening (by simp) e.1).half .none (by simpa using apart)⟩
  rintro _ s2 _ w2 m2 q2 ⟨rfl, b, hy, ⟨op, al, ⟨nn, is⟩, fresh, lb⟩, -⟩
  have B2 := B1.opening op
  have hx2 := hx1.opening (by simp) op
  obtain ⟨n2, D2⟩ := B2.desk
  have h2 := D2.obj
  have d1 := is.db
  have d2 := is.pend
  simp only [St.alloc] at d1 d2
  have nd : (o :: p :: (i :: a.own) ++ (s1.next :: b.own)).Nodup := by
    refine List.nodup_append.mpr ⟨apart, hy.nodup, fun u hu v hv => ?_⟩
    have e1 : u < s1.next := by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact o1
      · exact p1
      · exact hx1.lt u (by simpa using hu)
    have e2 : s1.next ≤ v := by
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hv
      omega
    omega
  clear B1 hx1 m1 q1 co t1
  go
  refine Done.stepL .memory ?_
  rw [← hT]
  clear hT
  have fs : setField n!"_b" (.obj (.ref s1.next)) (fields2 p (.obj (.ref i)) (.lit .none) x.label owner stamp) =
      fields2 p (.obj (.ref i)) (.obj (.ref s1.next)) x.label owner stamp := rfl
  rw [fs]
  have B3 := B2.set (gs := fields2 p (.obj (.ref i)) (.obj (.ref s1.next)) x.label owner stamp) rfl
    (B2.files.setCtl {w2.ctl with b := ⟨.bob, x.epoch⟩})
  have g3 : Grow [o] s2 (s2.setCell o (.inst .Controller (fields2 p (.obj (.ref i)) (.obj (.ref s1.next)) x.label owner stamp))) :=
    (Grow.refl _ _).setCell _ _ (.inr (by simp))
  have far1 : ∀ l ∈ i :: a.own, l ∉ [o] := fun l hl e => by
    simp only [List.mem_singleton] at e; subst e
    exact (List.nodup_cons.mp apart).1 (List.mem_cons_of_mem _ hl)
  have far2 : ∀ l ∈ s1.next :: b.own, l ∉ [o] := fun l hl e => by
    simp only [List.mem_singleton] at e; subst e
    exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (List.mem_append_right (i :: a.own) hl))
  have key := open_end q C d y (by exact m2) (by exact q2) pair owner stamp i s1.next a b B3
    ⟨by show w2.policy = _; rw [al.policy]; exact S'.policy, by show w2.ctl.label = _; rw [al.ctl]; exact S'.label,
      by show w2.ctl.owner = _; rw [al.ctl]; exact S'.owner, S'.drawn, by show w2.ctl.disabled = _; rw [al.ctl]; exact S'.enabled,
      by show w2.ctl.stamp = _; rw [al.ctl]; exact S'.stamp⟩
    (by show w2.ctl.a = _; rw [al.ctl]; exact wa) rfl (hx2.grow g3 far1 rfl) (hy.grow g3 far2 rfl) la lb nd
    (fun k => ⟨fun z e => (hs k).1 z (by rw [← al.policy]; exact e), fun z e => (hs k).2 z (by rw [← al.site]; exact e)⟩)
    (fun k => by
      obtain ⟨z, _, e, _, _, _, _, m⟩ := is.store
      have h1 := small k
      have h2 := (fits k z e).1
      have h3 := op.others ⟨.alice, x.epoch⟩ (fun e => by cases e)
      exact ⟨h1.1, h1.2.1, by show (w2.handle _).mark < _; rw [h3]; exact h1.2.2, by show (w2.handle _).mark < _; omega⟩) L l0
  simp only [Controller_open_body, dropS, tryBody] at key
  exact key

theorem open_cores (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair owner stamp : Nat) (B : Rough s0 o p (fields2 p noneV noneV x.label owner stamp) s w)
    (S' : Setup x owner stamp w) (hs : q → Sound w) (small : q → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : Boots q C d k x w) (L : PyBC.Env Obj) (l : OpenNames o pair x L) :
    Done (EndsL q s0.txns (openCores pair x) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (dropS 12 (tryBody (dropS 3 Controller_open_body))) none L s) := by
  have l0 := l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := l
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  have t0 := B.grow.txns
  have lo := D.obj_lt
  unfold openCores
  simp only [Controller_open_body, dropS, tryBody, tr]
  ev []
  hold T hT
  go
  generalize hS : s.alloc (.dict [(.lit (.str n!"minimum"), .lit (.int x.sender))]) = s1
  have nx : s.next + 1 = s1.next := by rw [← hS]; rfl
  have g1 : Grow [] s s1 := by rw [← hS]; exact Grow.alloc (.refl _ _) _
  have B1 := B.step g1 (w1 := w) (by rw [← hS]; exact B.files)
  have m1 : s1.mode = .live := by rw [← hS]; exact h
  have q1 : q → Quiet s1.env := by rw [← hS]; exact hq
  have u1 : supply s.env = supply s1.env := by rw [← hS]; rfl
  have t1 := B1.grow.txns
  rw [nx, u1]
  clear hS nx g1 h1 D lo h hq u1 t0
  have ne := B.old
  have nw := B.new
  clear B
  have co := open_core_min q C d k noYield s1 w ⟨.alice, x.epoch⟩ x.sender m1 q1 B1.files B1.under boots.fits1 boots.first
  simp only [storeV, anchorV, nat] at co
  have o1 : o < s1.next := by obtain ⟨_, D1⟩ := B1.desk; exact D1.obj_lt
  have p1 : p < s1.next := by obtain ⟨_, D1⟩ := B1.desk; exact D1.pol_lt
  have op' : o ≠ p := by omega
  lcall co => fun e => ⟨l1, (B1.opening e.1).torn0 rfl rfl .none .none (by simpa using op')⟩
  rintro _ s2 _ w2 m2 q2 ⟨rfl, a, hx, ⟨op, al, ⟨nn, is⟩, fresh, la⟩, ran⟩
  have B2 := B1.opening op
  obtain ⟨n2, D2⟩ := B2.desk
  have h2 := D2.obj
  have d1 := is.db
  have d2 := is.pend
  simp only [St.alloc] at d1 d2
  have nd : (o :: p :: (s1.next :: a.own)).Nodup := by
    have k := hx.nodup
    refine List.nodup_cons.mpr ⟨fun u => ?_, List.nodup_cons.mpr ⟨fun u => ?_, k⟩⟩ <;>
      simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at u <;> omega
  clear B1 m1 q1 co t1
  go
  refine Done.stepL .memory ?_
  rw [← hT]
  clear hT
  have fs : setField n!"_a" (.obj (.ref s1.next)) (fields2 p (.lit .none) (.lit .none) x.label owner stamp) =
      fields2 p (.obj (.ref s1.next)) noneV x.label owner stamp := rfl
  rw [fs]
  have B3 := B2.set (gs := fields2 p (.obj (.ref s1.next)) noneV x.label owner stamp) rfl
    (B2.files.setCtl {w2.ctl with a := ⟨.alice, x.epoch⟩})
  have g3 : Grow [o] s2 (s2.setCell o (.inst .Controller (fields2 p (.obj (.ref s1.next)) noneV x.label owner stamp))) :=
    (Grow.refl _ _).setCell _ _ (.inr (by simp))
  have far1 : ∀ l ∈ s1.next :: a.own, l ∉ [o] := fun l hl e => by
    simp only [List.mem_singleton] at e; subst e
    exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ hl)
  have key := open_second q C d k y (by exact m2) (by exact q2) pair owner stamp s1.next a B3
    ⟨by show w2.policy = _; rw [al.policy]; exact S'.policy, by show w2.ctl.label = _; rw [al.ctl]; exact S'.label,
      by show w2.ctl.owner = _; rw [al.ctl]; exact S'.owner, S'.drawn, by show w2.ctl.disabled = _; rw [al.ctl]; exact S'.enabled,
      by show w2.ctl.stamp = _; rw [al.ctl]; exact S'.stamp⟩
    rfl (hx.grow g3 far1 rfl) la nd
    (fun k => ⟨fun z e => (hs k).1 z (by rw [← al.policy]; exact e), fun z e => (hs k).2 z (by rw [← al.site]; exact e)⟩)
    (fun k => by
      obtain ⟨z, _, e, _, _, _, _, m⟩ := is.store
      have h1 := small k
      have h2 := (boots.fits1 k z e).1
      exact ⟨h1.1, h1.2, by show (w2.handle _).mark < _; omega⟩)
    (fun k => boots.fits2 k _ _ ran rfl) (boots.second _ _ ran rfl) L l0
  simp only [Controller_open_body, dropS, tryBody] at key
  exact key

theorem open_claim (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (h : s.mode = .live) (hq : q → Quiet s.env)
    (pair : Nat) (B : Rough s0 o p (fields1 p noneV noneV) s w) (hp : w.policy = some x) (hs : q → Sound w)
    (small : q → x.epoch < 9223372036854775808 ∧ x.serial < 9223372036854775808)
    (boots : ∀ w1 : World, w1 = {w with site := w1.site, ctl := w1.ctl} → Boots q C d k x w1)
    (L : PyBC.Env Obj) (l : OpenNames o pair x L) :
    Done (EndsL q s0.txns (openClaim pair x) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Made q o s0 s' w')
      (fun L' s' w' => L' n!"self" = some (.obj (.ref o)) ∧ Unfinished o s0.txns s' w'))
      (evalSs (prims C (call C (d + 5)) .Controller_open y) 0 ctlOpen_sc (dropS 8 (tryBody (dropS 3 Controller_open_body))) none L s) := by
  have l0 := l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := l
  obtain ⟨n, D⟩ := B.desk
  have h1 := D.obj
  have t0 := B.grow.txns
  have lo := D.obj_lt
  unfold openClaim
  simp only [Controller_open_body, dropS, tryBody, tr]
  have pol : ∃ x', x' = x ∧ w.policy = some x' := ⟨x, rfl, hp⟩
  clear hp
  go
  refine Done.stepL .memory ?_
  have out : ∀ {w1 : World} {gs : List (Name × V)}, gs.lookup n!"_policy" = some (.obj (.ref p)) → gs.lookup n!"_a" = some noneV →
      gs.lookup n!"_b" = some noneV → Files s.world w1 → Unfinished o s0.txns (s.setCell o (.inst .Controller gs)) w1 := fun a b c f =>
    (B.set a f).torn0 b c .none .none (by have := B.old; have := B.new; simp; omega)
  rcases ht : s.env.tokens with _ | ⟨t, ts⟩
  · go
    exact Ends.exc rfl h hq (isExc _ _) (.bind_raised (.no_token_of ht)) ⟨l1, out rfl rfl rfl (B.files.setCtl _)⟩
  go
  refine Done.stepL (.token_of ht) (Done.stepL .memory (Done.stepL .memory ?_))
  at_call S hS W hW
  obtain ⟨x', e, hp⟩ := pol
  rw [e] at hp
  clear e x'
  have eW : W = {w with ctl := W.ctl} := by rw [← hW]
  have cW : W.ctl.label = x.label ∧ W.ctl.owner = t + 1 ∧ W.ctl.disabled = false := by rw [← hW]; exact ⟨rfl, rfl, rfl⟩
  have fs : setField n!"_disabled" (.lit (.bool false)) (setField n!"_owner" (.obj (.named false (t + 1)))
      (setField n!"_label" (.lit (.bytes (encB (labelBytes x.label)))) (fields1 p (.lit .none) (.lit .none)))) =
      fields1 p noneV noneV ++ [(n!"_label", labelV x.label), (n!"_owner", namedV (t + 1)), (n!"_disabled", boolV false)] := rfl
  have B1 := (((B.set (gs := setField n!"_label" (.lit (.bytes (encB (labelBytes x.label)))) (fields1 p (.lit .none) (.lit .none))) rfl B.files).step
    (s1 := (s.setCell o (.inst .Controller (setField n!"_label" (.lit (.bytes (encB (labelBytes x.label)))) (fields1 p (.lit .none) (.lit .none))))).setEnv
      {faults := s.env.faults, coins := s.env.coins, tokens := ts, choices := s.env.choices}) (by grows) B.files).set
    (gs := fields1 p noneV noneV ++ [(n!"_label", labelV x.label), (n!"_owner", namedV (t + 1)), (n!"_disabled", boolV false)]) rfl
    (B.files.setCtl W.ctl))
  rw [fs] at hS
  rw [hS, ← eW] at B1
  have hs1 : q → Sound W := by rw [eW]; exact hs
  have m1 : S.mode = .live := by rw [← hS]; exact h
  have q1 : q → Quiet S.env := by rw [← hS]; exact hq
  have u1 : supply {faults := s.env.faults, coins := s.env.coins, tokens := ts, choices := s.env.choices} = supply S.env := by rw [← hS]; rfl
  have hp1 : W.policy = some x := by rw [eW]; exact hp
  rw [u1]
  clear hS hW fs h1 D lo t0 h hq u1 out ht B hs hp
  obtain ⟨n1, D1⟩ := B1.desk
  have h1 := D1.obj
  have t1 := B1.grow.txns
  have open0 : (o :: p :: ([] : List Nat) ++ []).Nodup := by have := B1.old; have := B1.new; simp; omega
  refine Done.stepL .memory ?_
  lcall raw_history q C (d + 3) noYield S W m1 q1 B1.files o p n1 _ D1 rfl (fun k y e => ((hs1 k).1 y e).2) =>
    fun e => ⟨l1, (B1.step e.grow (by rw [e.files, e.world]; exact B1.files)).torn0 rfl rfl .none .none open0⟩
  rintro _ s2 _ w2 m2 q2 ⟨rfl, ⟨z, hz, rfl, k1, k2⟩, me⟩
  obtain rfl := me.world
  have B2 := B1.step me.grow (w1 := w2) (by rw [me.files]; exact B1.files)
  clear B1 D1 h1 t1 m1 q1 me
  obtain ⟨c1, c2, c3⟩ := cW
  rw [c2]
  have wit := raw_witness q C (d + 3) noYield s2 w2 m2 q2 B2.files B2.under pair x.epoch x.serial x.sender x.receiver (t + 1) 0 false false
    true [z.prior, z.pending] [namedV z.prior, namedV z.pending] (fun y => memV_names false y [z.prior, z.pending]) [] none
    (fun _ e => by cases e) (fun k => (hs1 k).2)
  replace wit := wit.sat (witness_some _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _)
  simp only [ownerV_ne (show ¬ t + 1 = 0 by omega), ownerV_zero, List.map_nil, optLabel, nat, siteV, namedV, boolV, noneV] at wit
  have t2 := B2.grow.txns
  ev [m2]
  lcall wit => fun e => ⟨l1, (B2.step e.grow e.files).torn0 rfl rfl .none .none open0⟩
  rintro _ s3 _ w3 m3 q3 ⟨⟨rfl, p3⟩, st, rfl⟩
  have B3 := B2.step p3.grow (w1 := w3) p3.files
  obtain ⟨n3, D3⟩ := B3.desk
  have h3 := D3.obj
  simp only [Host.need, optNamed, namedV, tr]
  hold T hT
  ev [m3, h3, l1]
  refine Done.stepL .memory ?_
  rw [← hT]
  clear hT
  have fs : setField n!"_stamp" (.obj (.named false st)) (fields1 p noneV noneV ++ [(n!"_label", labelV x.label),
      (n!"_owner", .obj (.named false (t + 1))), (n!"_disabled", boolV false)]) = fields2 p noneV noneV x.label (t + 1) st := rfl
  have B4 := B3.set (gs := fields2 p noneV noneV x.label (t + 1) st) rfl (B3.files.setCtl {w3.ctl with stamp := st})
  have o3 := p3.only
  have key := open_cores q C d k y (by exact m3) (by exact q3) pair (t + 1) st B4
    ⟨by show w3.policy = _; rw [o3]; exact hp1, by show w3.ctl.label = _; rw [o3]; exact c1, by show w3.ctl.owner = _; rw [o3]; exact c2,
      by omega, by show w3.ctl.disabled = _; rw [o3]; exact c3, rfl⟩
    (fun k => ⟨fun z e => (hs1 k).1 z (by rw [o3] at e; exact e), fun z e => p3.ok (hs1 k).2 z e⟩) small
    (boots _ (by rw [o3, eW])) L l0
  simp only [Controller_open_body, dropS, tryBody] at key
  rw [← fs] at key
  exact key
end
end BCRun
