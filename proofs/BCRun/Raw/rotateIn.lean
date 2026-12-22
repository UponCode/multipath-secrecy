import BCRun.Guard
import BCRun.Came
import BCRun.Stmt
import BCRun.Raw.resume
import BCRun.Raw.identities
import BCRun.Raw.marksOf
import BCRun.Raw.fail
import BCRun.Raw.commit
import BCRun.Raw.stage

set_option autoImplicit false

/-! What `controller.Controller.rotate` does with the two endpoints of the next epoch. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Role Loose Request Bytes Word serialOf Handover)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def rotate_sc : Scope := ⟨[n!"self", n!"req", n!"ticket", n!"a", n!"b", n!"record", n!"depth", n!"left", n!"right", n!"taken",
  n!"label", n!"x", n!"y", n!"pins", n!"updated", n!"marks", n!"pending"], [], [], Controller_rotate_around.imports⟩

/-- The transaction on the policy at the end of `rotate`. -/
def rotatePaper (req : Loose Request) (depth label : Nat) (pins : Nat × Nat) (x y : Ref) : HM ((Nat × Nat) × Nat) :=
  Host.transaction .policy (do
    let now ← Host.self? Host.Control.depth
    let updated ← Host.Policy.guarded (fun p => decide (p.epoch = now ∧ p.revoked = false ∧ p.serial = serialOf req)) fun p => {p with epoch := depth, label := label, left := pins.1, right := pins.2}
    if (decide (updated ≠ 1)) then do
      Host.raise
    else do
      let marks ← Host.marksOf x y
      let _ ← Host.Policy.edit fun p => {p with sender := marks.1, receiver := marks.2}
      let pending ← Host.Controller.stage
      pure (marks, pending))

/-- `if y.status()["state"] == "waiting_activation": y.resume(label, depth)`. -/
def resumed (y : Ref) (label depth : Nat) : HM Unit := do
  let t21 ← Host.Core.status y
  if (decide (t21.state = Word.waitingActivation)) then do
    let _ ← Host.Core.resume y label depth
    pure ()
  else do
    pure ()

/-- What `rotate` does with the two new endpoints. -/
def rotateIn (C : Crypto) (req : Loose Request) (a : Ref) (doc : Bytes) (label depth : Nat) (x y : Ref) : HM Unit := do
  let pins ← Host.identities x y label depth
  let t19 ← (do let old ← Host.attr a Host.Handle.label; Host.Core.activate C x doc old)
  let () ← (if (decide (t19 ≠ Word.opened)) then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let () ← resumed y label depth
  let t23 ← Host.Core.status x
  let t25 ← (if (decide (t23.state ≠ Word.open)) then pure true else
    do
        let t24 ← Host.Core.status y
        pure (decide (t24.state ≠ Word.open)))
  let () ← (if t25 then do
      let _ ← (Host.Controller.fail : HM Unit)
      pure ()
    else do
      pure ())
  let (marks, pending) ← rotatePaper req depth label pins x y
  let _ ← Host.Controller.commit depth (serialOf req) marks pending []
  pure ()

@[bc] theorem eqTop_taken (s : St) (st : Word) :
    eqTop s (wordV st) (.lit (.str n!"taken")) = some (decide (st = .taken)) := eqTop_word s st .taken
@[bc] theorem eqTop_waiting (s : St) (st : Word) :
    eqTop s (wordV st) (.lit (.str n!"waiting_activation")) = some (decide (st = .waitingActivation)) :=
  eqTop_word s st .waitingActivation
@[bc] theorem eqTop_opened (s : St) (st : Word) :
    eqTop s (receiptWordV st) (.lit (.str n!"opened")) = some (decide (st = .opened)) := by
  by_cases h : st = .waitingReceipt
  · subst h
    show eqV (.lit (.str n!"waiting_for_receipt")) (.lit (.str n!"opened")) = _
    simp only [eqV_lit, constEq]; rfl
  · have : receiptWordV st = wordV st := by cases st <;> first | rfl | exact absurd rfl h
    rw [this]; exact eqTop_word s st .opened

theorem Openable.mono {m n : Nat} {z : Host.Store} (h : Openable n z) (k : m ≤ n) : Openable m z := ⟨by have := h.1; omega, h.2⟩

/-- What `rotate` asks of the two endpoints of the next epoch once Bob has taken the ticket, at `w`: that the stores can be opened, one
after the other, that their numbers fit, and what `open_with_receipt` needs when both are open. -/
structure Next (q : Prop) (C : Crypto) (d k kr : Nat) (l r : Ref) (w : World) : Prop where
  first : OpensStore q C d k l 0 w
  row1 : q → ∀ z, w.store l = some z → Openable (k + kr + 4) z
  second : ∀ w1, Gave q (Host.Core.open l 0) () w w1 → OpensStore q C d k r 0 w1
  row2 : q → ∀ w1, Gave q (Host.Core.open l 0) () w w1 → ∀ z, w1.store r = some z → Openable (k + kr + 4) z
  unlocks : ∀ w1 w2 x t o, Gave q (Host.Core.open l 0) () w w1 → Gave q (Host.Core.open r 0) () w1 w2 → Unlocks q C d kr l x t o w2

/-- The names of the body of the `with` block. -/
structure InNames (c : CAdr) (req : Loose Request) (depth label i j : Nat) (L : PyBC.Env Obj) : Prop where
  self : L n!"self" = some (.obj (.ref c.obj))
  req : L n!"req" = some (requestV req)
  a : L n!"a" = some (.obj (.ref c.ca))
  at_ : L n!"depth" = some (.lit (.int depth))
  label : L n!"label" = some (.lit (.bytes (encB (labelBytes label))))
  x : L n!"x" = some (.obj (.ref i))
  y : L n!"y" = some (.obj (.ref j))

section
variable {c : CAdr} {s0 s : St} {w0 w : World} {la lb : Ref} {i j mx my : Nat} {x z : Adr}

theorem PostP.ep {c : CAdr} {s s' : St} {w w' : World} {r : Ref} {a : Adr} {n : Nat} (p : PostP c s w s' w') (e : Ep s w r a n)
    (far : ∀ l ∈ a.own, l ∉ [c.obj, c.pol]) : Ep s' w' r a n :=
  e.cells (.inr fun l hl => p.grow.cells l (by
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact e.obj_lt
    · exact e.db_lt
    · exact e.pend_lt) (far l hl)) p.grow.next (by rw [p.only])
theorem PostP.co {c : CAdr} {s s' : St} {w w' : World} {a : Adr} {i : Nat} (p : PostP c s w s' w') (e : Co s i a)
    (far : i ∉ [c.obj, c.pol]) : Co s' i a :=
  ⟨(p.grow.cells i e.lt far).trans e.cell, Nat.lt_of_lt_of_le e.lt p.grow.next, e.own⟩
theorem Apart.farX (A : Apart c s0 w0 la lb i j x z) : ∀ l ∈ i :: x.own, l ∉ [c.obj, c.pol] := by
  intro l hl h
  have k := A.fx l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have := A.below l (by simp only [CAdr.own, List.mem_append, List.mem_cons]; rcases h with h | h <;> simp [h])
  omega
theorem Apart.farY (A : Apart c s0 w0 la lb i j x z) : ∀ l ∈ j :: z.own, l ∉ [c.obj, c.pol] := by
  intro l hl h
  have k := A.fy l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have := A.below l (by simp only [CAdr.own, List.mem_append, List.mem_cons]; rcases h with h | h <;> simp [h])
  omega

/-- The transaction on the policy and `_commit`. -/
theorem rotate_commit (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (A : Apart c s0 w0 la lb i j x z)
    (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (h : s.mode = .live) (hq : q → Quiet s.env)
    (hl : ∀ t ∈ s.txns, t.1 < s.next) (ht : s.txns.lookup c.pol = none) (hs : q → Sound w)
    (req : Loose Request) (ha : Asked req (serialOf req)) (label : Nat) (hlb : label < 18446744073709551616) (pins : Nat × Nat)
    (bd : q → w.ctl.depth + 1 < 9223372036854775808 ∧ mx < 9223372036854775808 ∧ my < 9223372036854775808)
    (gx : 1 ≤ (w.handle la).mark) (gy : 1 ≤ (w.handle lb).mark)
    (L : PyBC.Env Obj) (l : InNames c req (w.ctl.depth + 1) label i j L) (lp : L n!"pins" = some (.tup [namedV pins.1, namedV pins.2])) :
    Done (EndsL q s.txns (do
        let r ← rotatePaper req (w.ctl.depth + 1) label pins la lb
        let _ ← Host.Controller.commit (w.ctl.depth + 1) (serialOf req) r.1 r.2 []
        pure ()) w (supply s.env)
      (fun _ fl L' s2 w2 => fl = .go ∧ L' n!"depth" = some (.lit (.int (w.ctl.depth + 1))) ∧ Duo c s0 w0 la lb i j x z 0 0 mx my s2 w2)
      (fun _ s2 w2 => Duo c s0 w0 la lb i j x z 0 0 mx my s2 w2))
      (evalSs (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (dropS 4 (withBody (dropS 13 Controller_rotate_body))) none L s) := by
  obtain ⟨l1, l2, _, l4, l5, l6, l7⟩ := l
  obtain ⟨na, nb, hc⟩ := D.post.ct
  obtain ⟨n, hp⟩ := hc.pc
  have h1 := hp.obj
  have f := D.post.files
  have small := ha.small
  have ser := ha.serial
  simp only [Controller_rotate_body, dropS, withBody, tr]
  obtain ⟨nx, ex⟩ := D.hx.ep
  obtain ⟨ny, ey⟩ := D.hy.ep
  have kx := D.kx
  have ky := D.ky
  go
  lpiece Done.weaken (policy_with (c := c) (Q := fun s s2 w2 => PostP c s w s2 w2)
    (R := fun r fl L2 _ => fl = .go ∧ r.1 = ((w.handle la).mark, (w.handle lb).mark) ∧ r.2 ≠ 0 ∧
      L2 n!"self" = some (.obj (.ref c.obj)) ∧ L2 n!"req" = some (requestV req) ∧
      L2 n!"depth" = some (.lit (.int (w.ctl.depth + 1))) ∧ L2 n!"pending" = some (namedV r.2) ∧
      L2 n!"marks" = some (.tup [nat (w.handle la).mark, nat (w.handle lb).mark]))
    (PostP.keeps c w) h hq f hp ht (fun _ _ p f => .refl p f) (by ev [h, h1, l1]) ?_) (fun _ _ _ _ _ k => k) (fun _ _ _ k => D.paper A k)
  · intro s1 m1 q1 u1 wo hp1 tx nx' cells
    have h2 := hp1.obj
    have h3 := hp1.conn
    have b1 := hp1.obj_lt
    have b2 := hp1.pol_lt
    have b3 := hp1.ne
    have b4 := hp1.ne.symm
    have f1 : Files s1.world w := by rw [wo]; exact f
    have fp := f1.policy
    have ex1 : Ep s1 w la x nx := ex.cells (.inr fun j _ => cells j) (Nat.le_of_eq nx'.symm) rfl
    have ey1 : Ep s1 w lb z ny := ey.cells (.inr fun j _ => cells j) (Nat.le_of_eq nx'.symm) rfl
    have cx1 : Co s1 i x := ⟨(cells _).trans D.hx.co.cell, by rw [nx']; exact D.hx.co.lt, D.hx.co.own⟩
    have cy1 : Co s1 j z := ⟨(cells _).trans D.hy.co.cell, by rw [nx']; exact D.hy.co.lt, D.hy.co.own⟩
    clear u1 wo tx nx' cells hp ex ey h1
    simp only [tr]
    ev [m1, h2, h3, l1, l2, l4, l5, lp, ser]
    dop e1
    rcases hz : s1.world.policy with _ | z'
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind_raised (.fails (by simp [fp, hz]))) (by paper f1)
    have wz : w.policy = some z' := fp.trans hz
    by_cases big : w.ctl.depth + 1 < 9223372036854775808
    rotate_left
    · go
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind_raised (.refused fun x => big (bd x).1)) (by paper f1)
    have big' : w.ctl.depth < 9223372036854775808 := by omega
    by_cases k1 : z'.epoch = w.ctl.depth ∧ z'.revoked = false ∧ z'.serial = serialOf req
    rotate_left
    · go
      have same : ({w with policy := some z'} : World) = w := by rw [← wz]
      exact Ends.exc (by left) m1 (by calm) (isExc _ _) (.bind (.done (by simp only [wz, Option.map_some]; go; rfl)) .raise)
        (by paper same ▸ f1.setPolicy (some z'))
    go
    refine Done.stepL (.done (by simp only [wz, Option.map_some]; go; rfl)) ?_
    go
    at_call s2 e2 w2 e3
    have p2 : PostP c s1 w s2 w2 := by
      rw [← e2, ← e3]
      clear e2 e3
      paper f1.setPolicy _ with fun x => ⟨fun z e => by cases e; exact ⟨(x.1 _ wz).1, (x.1 _ wz).2⟩, x.2⟩
    have ho : w2.handle = w.handle := by rw [← e3]
    have m2 : s2.mode = .live := by rw [← e2]; exact m1
    have q2 : q → Quiet s2.env := by rw [← e2]; calm
    have u2 : supply s1.env = supply s2.env := by rw [← e2]; clear e2 e3; left
    rw [u2]
    clear e2 e3 u2 h2 h3 b1 b2 b3 b4 hz wz fp k1
    obtain ⟨n2, hp2⟩ := p2.pc
    have f2 := p2.files
    have t2 := p2.grow.txns
    have ex2 := p2.ep ex1 fun l k => A.farX l (by simp [k])
    have ey2 := p2.ep ey1 fun l k => A.farY l (by simp [k])
    have cx2 := p2.co cx1 (A.farX _ (by simp))
    have cy2 := p2.co cy1 (A.farY _ (by simp))
    clear ex1 ey1 cx1 cy1
    lcall raw_marksOf q C (d + 4) noYield s2 w2 m2 q2 la lb x z i j nx ny cx2 cy2 ex2 ey2 => fun e => e.elim
    rintro _ s3 _ w3 m3 q3 ⟨rfl, rfl, e2, e3⟩
    obtain rfl := e2.symm
    obtain rfl := e3.symm
    simp only [ho] at *
    have h2 := hp2.obj
    have h3 := hp2.conn
    have b1 := hp2.obj_lt
    have b2 := hp2.pol_lt
    have b3 := hp2.ne
    have b4 := hp2.ne.symm
    have fp := f2.policy
    clear ex2 ey2 cx2 cy2 m3 q3
    go
    dop e2 with exact p2.trans (by paper f2)
    rcases hz : s2.world.policy with _ | z'
    · go
      exact Ends.exc (by left) m2 (by calm) (isExc _ _) (.bind_raised (.fails (by simp [fp, hz]))) (p2.trans (by paper f2))
    have wz : w2.policy = some z' := fp.trans hz
    by_cases j1 : (w.handle la).mark < 9223372036854775808
    rotate_left
    · go
      exact Ends.exc (by left) m2 (by calm) (isExc _ _) (.bind_raised (.refused fun x => j1 (Nat.lt_of_le_of_lt kx (bd x).2.1)))
        (p2.trans (by paper f2))
    by_cases j2 : (w.handle lb).mark < 9223372036854775808
    rotate_left
    · go
      exact Ends.exc (by left) m2 (by calm) (isExc _ _) (.bind_raised (.refused fun x => j2 (Nat.lt_of_le_of_lt ky (bd x).2.2)))
        (p2.trans (by paper f2))
    go
    refine Done.stepL (.done (by simp only [wz, Option.map_some]; rfl)) ?_
    at_call s3 e3 w3 e4
    have p3 : PostP c s1 w s3 w3 := by
      rw [← e3, ← e4]
      clear e3 e4
      exact p2.trans (by paper f2.setPolicy _ with fun x => ⟨fun z e => by cases e; exact ⟨⟨gx, gy⟩, (x.1 _ wz).2⟩, x.2⟩)
    have m3 : s3.mode = .live := by rw [← e3]; exact m2
    have q3 : q → Quiet s3.env := by rw [← e3]; calm
    have u3 : supply s2.env = supply s3.env := by rw [← e3]; clear e3 e4; left
    have t3 := p3.grow.txns
    rw [u3]
    clear e3 e4 u3 h2 h3
    obtain ⟨n3, hp3⟩ := p3.pc
    lcall raw_stage q C (d + 2) noYield s3 w3 m3 q3 p3.files c n3 hp3 (fun x y k => ((p3.sound (hs x)).1 y k).2) => p3.trans
    rintro _ s4 r w4 m4 q4 ⟨rfl, hr, p4⟩
    go
    exact Ends.ret rfl m4 q4 (.pure _) ⟨p3.trans p4, rfl, rfl, hr, by go, by go, by go, by go, by go⟩
  · rintro ⟨⟨r1, r2⟩, r⟩ fl L1 s1 w1 m1 q1 ⟨p1, rfl, hr1, hr, g1, g2, g3, g4, g5⟩
    simp only [Prod.mk.injEq] at hr1
    obtain ⟨rfl, rfl⟩ := hr1
    obtain ⟨n1, hp1⟩ := p1.pc
    have h2 := hp1.obj
    have ho : w1.handle = w.handle := by rw [p1.only]
    have ed : w1.ctl.depth = w.ctl.depth := by rw [p1.same]
    have t1 := p1.grow.txns
    have hl1 : ∀ t ∈ s1.txns, t.1 < s1.next := by
      rw [t1]; exact fun t k => Nat.lt_of_lt_of_le (hl t k) p1.grow.next
    have com := raw_commit q C (d + 2) noYield s1 w1 m1 q1 p1.files hl1 c n1 hp1 (w.ctl.depth + 1) (serialOf req)
      (w.handle la).mark (w.handle lb).mark r hr [] (fun k => ⟨⟨(bd k).1, small, Nat.lt_of_le_of_lt kx (bd k).2.1,
        Nat.lt_of_le_of_lt ky (bd k).2.2⟩, fun _ h => by cases h⟩) (fun k => (p1.sound (hs k)).2)
    simp only [nat, namedV, List.map_nil] at com g4 g5
    go
    lcall com => fun e => D.paper A (p1.trans e)
    rintro _ s2 _ w2 m2 q2 ⟨rfl, p2⟩
    go
    exact .ret rfl m2 q2 (.pure _) ⟨rfl, g3, D.paper A (p1.trans p2)⟩
/-- `v` is a dictionary with the word `x` under `state`. -/
def Says (s : St) (x : Word) (v : V) : Prop :=
  ∃ k kvs, v = .obj (.ref k) ∧ s.cell k = some (.dict kvs) ∧ dictFind (.lit (.str n!"state")) kvs = some (some (wordV x))

/-- The second endpoint is closed; the first one is still open. -/
theorem Duo.shutY (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (A : Apart c s0 w0 la lb i j x z) {s' : St} {w' : World}
    (p : Shut lb z s w s' w') : PostN [la, lb] 0 0 c s0 w0 s' w' ∧ Held la i x s' w' := by
  obtain ⟨n, e⟩ := D.hx.ep
  refine ⟨D.post.shut A.below A.new (by simp) (fun l hl => A.fy l (by simp [hl])) p,
    D.hx.along (fun l hl => p.grow.cells l ?_ ?_) p.grow.next (p.others A.ne) p.grow.txns⟩
  · simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at hl
    have := D.hx.co.lt; have := e.obj_lt; have := e.db_lt; have := e.pend_lt
    omega
  · intro k
    refine A.dis l hl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k <;> simp [Adr.own, k]

theorem Duo.statusX {q : Prop} (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (A : Apart c s0 w0 la lb i j x z) (C : Crypto) (d : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (bd : q → mx + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Core.status la) w (supply s.env)
      (fun r v s' w' => Says s' r.state v ∧ Duo c s0 w0 la lb i j x z 0 0 (mx + 1) my s' w')
      (fun s' w' => Duo c s0 w0 la lb i j x z 0 0 (mx + 1) my s' w')
      (call C (d + 3) .Core_status none noYield [.obj (.ref i)] [] s) := by
  obtain ⟨n, e⟩ := D.hx.ep
  have kx := D.kx
  refine ((raw_status q C d noYield s w la x n i h hq D.post.files e D.hx.co D.hx.idle (fun k => by have := bd k; omega)).onlyAt
    (Host.Own.status _)).imp (fun r v s' w' k => ?_) fun s' w' k => D.onX A k.1 k.2.alike (Nat.le_refl _)
  obtain ⟨⟨⟨u, a, kvs, hu, rfl, rfl, hcell, _, _, sv⟩, mk, p⟩, o⟩ := k
  have sv := sv.state
  simp only [strV] at sv
  simp only [report_state]
  exact ⟨⟨a, kvs, rfl, hcell, sv⟩, D.onX A p o.alike (Nat.le_refl _)⟩

theorem Duo.statusY {q : Prop} (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (A : Apart c s0 w0 la lb i j x z) (C : Crypto) (d : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (bd : q → my + 1 < 9223372036854775808) :
    Ends q s.txns (Host.Core.status lb) w (supply s.env)
      (fun r v s' w' => Says s' r.state v ∧ Duo c s0 w0 la lb i j x z 0 0 mx (my + 1) s' w')
      (fun s' w' => Duo c s0 w0 la lb i j x z 0 0 mx (my + 1) s' w')
      (call C (d + 3) .Core_status none noYield [.obj (.ref j)] [] s) := by
  obtain ⟨n, e⟩ := D.hy.ep
  have ky := D.ky
  refine ((raw_status q C d noYield s w lb z n j h hq D.post.files e D.hy.co D.hy.idle (fun k => by have := bd k; omega)).onlyAt
    (Host.Own.status _)).imp (fun r v s' w' k => ?_) fun s' w' k => D.onY A k.1 k.2.alike (Nat.le_refl _)
  obtain ⟨⟨⟨u, a, kvs, hu, rfl, rfl, hcell, _, _, sv⟩, mk, p⟩, o⟩ := k
  have sv := sv.state
  simp only [strV] at sv
  simp only [report_state]
  exact ⟨⟨a, kvs, rfl, hcell, sv⟩, D.onY A p o.alike (Nat.le_refl _)⟩

/-- `self._fail(..)` inside the block. -/
theorem Duo.fails {q : Prop} (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (A : Apart c s0 w0 la lb i j x z) (R : Ready q c s0 w0 0 0)
    (C : Crypto) (d : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (reason : Nat) :
    Ends q s.txns (Host.Controller.fail : HM Unit) w (supply s.env) (fun _ _ _ _ => False)
      (fun s' w' => Duo c s0 w0 la lb i j x z 0 0 mx my s' w')
      (call C (d + 4) .Controller_fail none noYield [.obj (.ref c.obj), .lit (.str reason)] [] s) := by
  obtain ⟨na, nb, hc⟩ := D.post.ct
  obtain ⟨n, hp⟩ := hc.pc
  have t1 := D.post.grow.txns
  exact (raw_fail Unit q C d noYield s w h hq D.post.files (by rw [t1]; exact fun t k => Nat.lt_of_lt_of_le (R.below t k) D.post.grow.next)
    c n hp (by rw [t1]; exact R.pol) (fun k => D.post.sound (R.sound k)) reason).imp (fun _ _ _ _ k => k) fun _ _ k => D.paper A k

/-- The body of the `with` block of `rotate`. `gx`, `gy`: both endpoints of the next epoch have been opened, so their marks are from
1 on; no method of the block sets one back. -/
theorem rotate_in (q : Prop) (C : Crypto) (d kr : Nat) (y : Yield) (A : Apart c s0 w0 la lb i j x z)
    (D : Duo c s0 w0 la lb i j x z 0 0 mx my s w) (h : s.mode = .live) (hq : q → Quiet s.env) (R : Ready q c s0 w0 0 0)
    (req : Loose Request) (ha : Asked req (serialOf req)) (label : Nat) (hlb : label < 18446744073709551616)
    (bd : q → w0.ctl.depth + 1 < 9223372036854775808 ∧ mx + kr + 1 < 9223372036854775808 ∧ my + 3 < 9223372036854775808)
    (lz : q → z.loaded = 0) (t : Nat) (kvs : List (V × V)) (doc : Bytes)
    (tc : s.cell t = some (.dict kvs)) (tl : t < s.next) (td : dictFind (strV n!"document") kvs = some (some (bytesV doc)))
    (U : Unlocks q C d kr la x doc (w.handle w0.ctl.a).label w)
    (gx : 1 ≤ (w.handle la).mark) (gy : 1 ≤ (w.handle lb).mark)
    (L : PyBC.Env Obj) (l : InNames c req (w0.ctl.depth + 1) label i j L) (l8 : L n!"taken" = some (.obj (.ref t))) :
    Done (EndsL q s.txns (rotateIn C req w0.ctl.a doc label (w0.ctl.depth + 1) la lb) w (supply s.env)
      (fun _ fl L' s2 w2 => fl = .go ∧ L' n!"depth" = some (.lit (.int (w0.ctl.depth + 1))) ∧ Duo c s0 w0 la lb i j x z 0 0 (mx + kr + 1) (my + 3) s2 w2)
      (fun _ s2 w2 => Duo c s0 w0 la lb i j x z 0 0 (mx + kr + 1) (my + 3) s2 w2))
      (evalSs (prims C (call C (d + 5)) .Controller_rotate y) 0 rotate_sc (withBody (dropS 13 Controller_rotate_body)) none L s) := by
  have l0 := l
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := l
  obtain ⟨nx, ex⟩ := D.hx.ep
  obtain ⟨ny, ey⟩ := D.hy.ep
  have t0 := D.post.grow.txns
  simp only [strV] at td
  have up : ∀ {mx' my' : Nat} {s2 : St} {w2 : World}, Duo c s0 w0 la lb i j x z 0 0 mx' my' s2 w2 → mx' ≤ mx + kr + 1 → my' ≤ my + 3 →
      Duo c s0 w0 la lb i j x z 0 0 (mx + kr + 1) (my + 3) s2 w2 := fun e a b =>
    ⟨e.post, e.hx, e.hy, Nat.le_trans e.kx a, Nat.le_trans e.ky b⟩
  unfold rotateIn
  simp only [Controller_rotate_body, dropS, withBody, tr]
  ev []
  hold T hT
  go
  have ids := raw_identities q C (d + 4) noYield s w h hq la lb x z i j nx ny D.hx.co D.hy.co ex ey label (w0.ctl.depth + 1)
  simp only [labelV_eq, nat] at ids
  lcall ids => fun e => up (D.mem A e) (by omega) (by omega)
  rintro _ s1 pins w1 m1 q1 ⟨rfl, p1⟩
  obtain rfl := p1.world
  have D1 := D.mem A p1
  have tc1 := (p1.grow.cells t tl (by simp)).trans tc
  clear p1 D tc tl ex ey ids h hq
  go
  rw [← hT]
  clear hT
  obtain ⟨L1, hL⟩ : ∃ L1, L1 = L.set n!"pins" (some (.tup [namedV pins.1, namedV pins.2])) := ⟨_, rfl⟩
  have lp : L1 n!"pins" = some (.tup [namedV pins.1, namedV pins.2]) := by rw [hL]; simp only [bc]
  have l9 : InNames c req (w0.ctl.depth + 1) label i j L1 := by
    rw [hL]
    exact ⟨by simp only [bc, l1], by simp only [bc, l2], by simp only [bc, l3], by simp only [bc, l4], by simp only [bc, l5],
      by simp only [bc, l6], by simp only [bc, l7]⟩
  replace l8 : L1 n!"taken" = some (.obj (.ref t)) := by rw [hL]; simp only [bc, l8]
  simp only [namedV] at hL
  rw [← hL]
  clear hL l0 l1 l2 l3 l4 l5 l6 l7
  have l0 := l9
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := l9
  obtain ⟨n1, ex⟩ := D1.hx.ep
  obtain ⟨na, nb, hc⟩ := D1.post.ct
  obtain ⟨n2, hp⟩ := hc.pc
  have h2 := hp.obj
  have h3 := hc.ca.cell
  have h4 := hc.ea.obj
  have h5 := D1.hx.co.cell
  have ea : w1.ctl.a = w0.ctl.a := by rw [D1.post.same]
  have kx := D1.kx
  have t1 := D1.post.grow.txns
  have below1 : ∀ t ∈ s1.txns, t.1 < s1.next := by
    rw [t1]; exact fun t k => Nat.lt_of_lt_of_le (R.below t k) D1.post.grow.next
  ev []
  hold T hT
  ev [Option.bind_some, m1, h2, h3, h4, h5, l1, l2, l3, l4, l5, l6, l7, l8, ea, tc1, td]
  lcall (((raw_activate q C (d + 3) noYield s1 w1 la x n1 i m1 q1 D1.post.files ex D1.hx.co doc (w1.handle w0.ctl.a).label kr D1.hx.idle
    (lookup_new fun t m => Nat.lt_of_lt_of_le (R.below t (D1.post.grow.txns ▸ m)) D1.post.grow.next)
    (fun k => by have := (bd k).2.1; omega) U).alike (Host.In.activate _ _ _ _)).after (P := fun v => 1 ≤ (v.handle la).mark ∧ 1 ≤ (v.handle lb).mark)
      fun _ _ _ e => ⟨marked_activate e nofun _ gx, marked_activate e nofun _ gy⟩) =>
      fun e => up (D1.onX A e.1 e.2 (Nat.le_refl _)) (by omega) (by omega)
  rintro _ s2 st w2 m2 q2 ⟨⟨⟨rep, p2⟩, o2⟩, b2⟩
  have D2 := D1.onX A p2 o2 (Nat.le_refl _)
  clear p2 o2 D1 tc1 td ex hc hp h2 h3 h4 h5 ea kx t1 below1 m1 q1 U
  obtain ⟨g, kv, rfl, hcell, _, _, hs, -⟩ := rep
  simp only [strV] at hs
  have t2 := D2.post.grow.txns
  by_cases op : st = .opened
  rotate_left
  · obtain ⟨na, nb, hc⟩ := D2.post.ct
    obtain ⟨n2, hp⟩ := hc.pc
    have h2 := hp.obj
    go
    lcall D2.fails A R C (d + 1) m2 q2 _ => fun e => up e (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  go
  rw [← hT]
  clear hT hs hcell op
  ev []
  stmt (?_ : Done (EndsL q s0.txns (resumed lb label (w0.ctl.depth + 1)) w2 (supply s2.env) (fun _ fl L' s' w' => fl = .go ∧ L' = L1 ∧
      Duo c s0 w0 la lb i j x z 0 0 (mx + kr) (my + 2) s' w' ∧ 1 ≤ (w'.handle la).mark ∧ 1 ≤ (w'.handle lb).mark)
    (fun _ s' w' => Duo c s0 w0 la lb i j x z 0 0 (mx + kr + 1) (my + 3) s' w')) _)
  · unfold resumed
    have h6 := D2.hy.co.cell
    simp only [tr]
    go
    lcall ((D2.statusY A C (d + 2) m2 q2 (fun k => by have := (bd k).2.2; omega)).after (P := fun v => 1 ≤ (v.handle la).mark ∧ 1 ≤ (v.handle lb).mark)
      fun _ _ _ e => ⟨marked_status e nofun _ b2.1, marked_status e nofun _ b2.2⟩) => fun e => up e (by omega) (by omega)
    rintro _ s3 r w3 m3 q3 ⟨⟨⟨g, kvs, rfl, hcell, hs⟩, D3⟩, b3⟩
    have h6 := D3.hy.co.cell
    have t3 := D3.post.grow.txns
    have ky := D3.ky
    clear D2 m2 q2
    by_cases op : r.state = .waitingActivation
    rotate_left
    · go
      exact .ret rfl m3 q3 (.pure _) ⟨rfl, rfl, ⟨D3.post, D3.hx, D3.hy, D3.kx, by omega⟩, b3⟩
    obtain ⟨n3, ey⟩ := D3.hy.ep
    go
    have res := (raw_resume q C d noYield s3 w3 lb z n3 j m3 q3 D3.post.files ey D3.hy.co label (w0.ctl.depth + 1) D3.hy.idle lz
      (fun k => by have := (bd k).2.2; omega)).onlyAt (Host.Own.resume _ _ _)
    simp only [labelV_eq, nat] at res
    lcall (res.after (P := fun v => 1 ≤ (v.handle la).mark ∧ 1 ≤ (v.handle lb).mark)
      fun _ _ _ e => ⟨marked_resume e nofun _ b3.1, marked_resume e nofun _ b3.2⟩) => fun e => up (D3.onY A e.1 e.2.alike (Nat.le_refl _)) (by omega) (by omega)
    rintro _ s4 _ w4 m4 q4 ⟨⟨⟨rfl, p4⟩, o4⟩, b4⟩
    go
    exact .ret rfl m4 q4 (.pure _) ⟨rfl, rfl, D3.onY A p4 o4.alike (Nat.le_refl _), b4⟩
  rintro _ _ L1 s3 w3 m3 q3 ⟨rfl, rfl, D3, b3⟩
  clear D2 m2 q2 t2 b2
  have h5 := D3.hx.co.cell
  have t3 := D3.post.grow.txns
  ev []
  hold T hT
  go
  lcall ((D3.statusX A C (d + 2) m3 q3 (fun k => by have := (bd k).2.1; omega)).after (P := fun v => 1 ≤ (v.handle la).mark ∧ 1 ≤ (v.handle lb).mark)
    fun _ _ _ e => ⟨marked_status e nofun _ b3.1, marked_status e nofun _ b3.2⟩) => fun e => up e (by omega) (by omega)
  rintro _ s4 r w4 m4 q4 ⟨⟨⟨g, kvs, rfl, hcell, hs⟩, D4⟩, b4⟩
  clear D3 m3 q3 h5 t3 b3
  have h6 := D4.hy.co.cell
  have t4 := D4.post.grow.txns
  by_cases op : r.state = .open
  rotate_left
  · obtain ⟨na, nb, hc⟩ := D4.post.ct
    obtain ⟨n2, hp⟩ := hc.pc
    have h2 := hp.obj
    go
    lcall D4.fails A R C (d + 1) m4 q4 _ => fun e => up e (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  go
  lcall ((D4.statusY A C (d + 2) m4 q4 (fun k => by have := (bd k).2.2; omega)).after (P := fun v => 1 ≤ (v.handle la).mark ∧ 1 ≤ (v.handle lb).mark)
    fun _ _ _ e => ⟨marked_status e nofun _ b4.1, marked_status e nofun _ b4.2⟩) => fun e => up e (by omega) (by omega)
  clear hcell hs op
  rintro _ s5 r5 w5 m5 q5 ⟨⟨⟨g5, kvs5, rfl, hcell, hs⟩, D5⟩, b5⟩
  clear D4 m4 q4 h6 t4 b4
  obtain ⟨na, nb, hc⟩ := D5.post.ct
  obtain ⟨n2, hp⟩ := hc.pc
  have h2 := hp.obj
  have t5 := D5.post.grow.txns
  by_cases op : r5.state = .open
  rotate_left
  · go
    lcall D5.fails A R C (d + 1) m5 q5 _ => fun e => up e (by omega) (by omega)
    exact fun _ _ _ _ _ _ k => k.elim
  go
  rw [← hT]
  have ed : w5.ctl.depth = w0.ctl.depth := by rw [D5.post.same]
  have key := rotate_commit q C d y A D5 m5 q5 (by rw [t5]; exact fun t k => Nat.lt_of_lt_of_le (R.below t k) D5.post.grow.next)
    (by rw [t5]; exact R.pol) (fun k => D5.post.sound (R.sound k)) req ha label hlb pins
    (fun k => by have := bd k; rw [ed]; omega) b5.1 b5.2 L1 (by rw [ed]; exact l0) lp
  rw [ed, t5] at key
  exact key.weaken (fun _ _ _ _ _ k => ⟨k.1, k.2.1, up k.2.2 (by omega) (by omega)⟩) fun _ _ _ k => up k (by omega) (by omega)
end

end BCRun
