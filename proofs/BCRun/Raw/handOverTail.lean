import BCRun.Rolled
import BCRun.Mark
import BCRun.Comp
import BCRun.Raw.successor
import BCRun.Raw.newStore
import BCRun.Raw.takeChunk
import BCRun.Raw.remember

set_option autoImplicit false

/-! `Endpoint.hand_over`: the statements that write the new store, from the check of the label to the record. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def handOver_sc : Scope := ⟨[n!"new_store", n!"new_anchor", n!"again", n!"record", n!"state", n!"count", n!"rows",
  n!"names", n!"seed", n!"key", n!"masks", n!"carrier", n!"carrier_key", n!"identifiers", n!"label", n!"ticket", n!"name", n!"_"],
  [n!"self"], [], Endpoint_handOver_around.imports⟩

/-- The end of the block of `hand_over` that writes the new store. -/
def handOver_tail : Stmts :=
    (.cons (.assign (.cons (.name n!"label") .nil) (.call (.attr (.name n!"self") n!"_successor") (.cons (.name n!"identifiers") .nil) [] .nil))
    (.cons (.assign (.cons (.name n!"ticket") .nil) (.call (.attr (.name n!"self") n!"_ticket") (.cons (.name n!"label") (.cons (.name n!"names") (.cons (.name n!"carrier") (.cons (.name n!"carrier_key") .nil)))) [] .nil))
    (.cons (.expr (.call (.attr (.name n!"self") n!"_new_store") (.cons (.name n!"new_store") (.cons (.name n!"new_anchor") (.cons (.name n!"seed") (.cons (.name n!"label") .nil)))) [n!"opening"] (.cons (.tuple (.cons (.name n!"key") (.cons (.name n!"masks") (.cons (.attr (.name n!"self") n!"session") .nil)))) .nil)))
    (.cons (.forIn (.tuple (.cons (.name n!"name") (.cons (.name n!"_") .nil))) (.subscript (.name n!"rows") (.slice .absent (.binop .add (.name n!"count") (.const (.int 1)))))
     (.cons (.expr (.call (.attr (.name n!"self") n!"_take_chunk") (.cons (.name n!"name") .nil) [n!"purpose"] (.cons (.const (.str n!"ticket")) .nil)))
     .nil))
    (.cons (.expr (.call (.attr (.name n!"self") n!"_remember") (.cons (.const (.str n!"issuer")) (.cons (.name n!"label") (.cons (.name n!"identifiers") (.cons (.name n!"ticket") (.cons (.call (.attr (.call (.attr (.name n!"hashlib") n!"sha256") (.cons (.name n!"ticket") .nil) [] .nil) n!"digest") .nil [] .nil) (.cons (.name n!"new_store") (.cons (.name n!"new_anchor") .nil))))))) [] .nil))
    .nil)))))

theorem cut_first {A : Type} (l : List A) (k : Nat) : cut l 0 k = l.take k := by simp [cut]

theorem successor_eq (r : Ref) (e : Host.Env) (w : World) : Host.Endpoint.successor r e w =
    if (w.handle r).sessionCap ≤ (w.handle r).depth + 1 then (.raised, e, w)
    else if (w.handle r).label + 1 < 18446744073709551616 then (.ok ((w.handle r).label + 1), e, w) else (.raised, e, w) := by
  show (if decide ((w.handle r).depth + 1 ≥ (w.handle r).sessionCap) = true then (Host.raise : Host.M Nat)
    else Host.nextLabel r) e w = _
  simp only [ge_iff_le, decide_eq_true_eq]
  split
  · rfl
  · show (if (w.handle r).label + 1 < 18446744073709551616 then (pure ((w.handle r).label + 1) : Host.M Nat) else Host.raise) e w = _
    split <;> rfl

theorem successor_ok {q : Prop} {r : Ref} {w w1 : World} {u u1 : Supply} {l : Nat}
    (h : Runs q (Host.Endpoint.successor r) w u (.ok l) w1 u1) :
    l = (w.handle r).label + 1 ∧ (w.handle r).label + 1 < 18446744073709551616 ∧ w1 = w := by
  obtain ⟨p, c, h, _⟩ := h
  have h := h [] []
  rw [successor_eq] at h
  split at h
  · exact nomatch congrArg (·.1) h
  · split at h
    · have h1 := congrArg (·.1) h
      injection h1 with h1
      exact ⟨h1.symm, ‹_›, (congrArg (·.2.2) h).symm⟩
    · exact nomatch congrArg (·.1) h

/-- Nothing but chunks of `r` has been taken since `w0`. -/
def Taking (r : Ref) (w0 w : World) : Prop :=
  Side r w0 w ∧ (w.store r).map (·.dev.record) = (w0.store r).map (·.dev.record)

theorem Taking.takeChunk {r : Ref} {w0 : World} (name : Nat) (p : Host.Purpose) :
    Holds (Taking r w0) (Host.Endpoint.takeChunk r name p) := by
  have side : Holds (Side r w0) (Host.Endpoint.takeChunk r name p) := Side.takeChunk name p
  have keep : Holds (fun w : World => (w.store r).map (·.dev.record) = (w0.store r).map (·.dev.record))
      (Host.Endpoint.takeChunk r name p) := by
    have look : ∀ {A : Type} (g : World → Option A), Holds (fun w : World => (w.store r).map (·.dev.record) =
        (w0.store r).map (·.dev.record)) (Host.find g) := fun g => .access fun w a w1 i e => by
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨_, _, _, rfl⟩ := e; exact i
    refine .ite .raise (.bind (.bind (look _) fun _ => .pure _) fun x => ?_)
    cases x with
    | none => exact .pure _
    | some x =>
      refine .bind (.access fun w a w1 i e => ?_) fun _ => .pure _
      cases hs : w.store r with
      | none => simp [hs] at e
      | some z =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨_, rfl⟩ := e
        rw [hs] at i
        show (Host.put w.store r _ r).map _ = _
        rw [Host.put_same]; exact i
  exact fun e w i => ⟨side e w i.1, keep e w i.2⟩

theorem join_texts (x y z : Bytes) : ∃ t, joinV true n!" " [textV x, textV y, textV z] = some (.lit (.str t)) := by
  unfold joinV
  simp only [textV, textOf_enc, List.mapM_cons, List.mapM_nil, Option.map, ite_true, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  exact ⟨_, rfl⟩

theorem each_more {σ α : Type} (f : σ → α → Host.M σ) (z : σ) (x : α) (xs : List α) :
    Host.each f z (x :: xs) = (f z x >>= fun z => Host.each f z xs) := rfl
theorem each_end {σ α : Type} (f : σ → α → Host.M σ) (z : σ) : Host.each f z [] = pure z := rfl

set_option hygiene false in
/-- One round of the loop: the chunk `$i` is taken. -/
local macro "taking" i:term : tactic => `(tactic| (
  proceed k5
  calleeL raw_takeChunk q C (d + 3) _ s5 w5 r a n2 m2 q2 f2 e2 $i .ticket
  rintro _ s6 z w6 h6 q6 ⟨rfl, p6⟩ run
  have g6 : Taking r w4 w6 := (Taking.takeChunk $i .ticket).run run g5
  have k6 : Rest q (supply s6.env) 0 r a n s w3 s6 w6 := ⟨h6, q6, rfl, Post.next p2 e2 p6⟩
  have hc6 := (p6.grow.cells c (by omega) oc).trans hc5
  have hk6 := (p6.grow.cells k (by omega) ok).trans hk5
  have hl6 := (p6.grow.cells l (by omega) ol).trans hl5
  have ht6 := (p6.grow.cells t (by omega) ot).trans ht5
  have ln6 := Nat.lt_of_lt_of_le ln5 p6.grow.next
  rw [p2.grow.txns]
  clear run h6 q6 p6 g5 k5 hc5 hk5 hl5 ht5
  clear e2 p2 f2 fs2 m2 q2 ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' ln5
  generalize supply s6.env = u6 at k6 ⊢
  proceed k6
  go))

set_option hygiene false in
/-- The iterator has given the row `$m`, the next call of `_take_chunk` is reached. -/
local macro "onto" m:term : tactic => `(tactic| (
  ev [rowV]
  go
  here s7 hs7
  vars L7 hL
  have k7 : Rest q u6 0 r a n s w3 s7 w6 := by
    subst hs7; exact ⟨by go, by calm, by left, p2.setCell t _ ge ot⟩
  have hc7 : s7.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; go
  have hk7 : s7.cell k = some (.list [textV t0, textV t1, textV t2]) := by subst hs7; go
  have hl7 : s7.cell l = some (.list [rowV (8, v0), rowV (9, v1), rowV (10, v2), rowV (11, v3)]) := by subst hs7; go
  have ht7 : s7.cell t = some (.iterList l $m) := by subst hs7; go
  have ln7 : t < s7.next := by subst hs7; go
  have e0 : L7 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, d0]
  have e1 : L7 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, d1]
  have e2' : L7 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, d2]
  have e3 : L7 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, d3]
  have e4 : L7 n!"label" = some (labelV ((w3.handle r).label + 1)) := by subst hL; simp only [bc, d4]
  have e5 : L7 n!"ticket" = some (bytesV (C.ticket .alice (w3.handle r).dataKey (w3.handle r).label ((w3.handle r).label + 1)
      [8, 9, 10] 11 v3)) := by subst hL; simp only [bc, d5]
  depart
  clear k6 hs7 hL hc6 hk6 hl6 ht6 ln6 d0 d1 d2 d3 d4 d5
  clear L5 s5 s6 w5
  revert k7 g6 hc7 hk7 hl7 ht7 ln7 e0 e1 e2' e3 e4 e5
  revert L7 s7 u6 w6
  intro w5 u5 s5 L5 g5 k5 hc5 hk5 hl5 ht5 ln5 d0 d1 d2 d3 d4 d5))

set_option maxHeartbeats 1000000 in
theorem handOver_tail_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n) (x : Host.Store)
    (hx : s.world.store r = some x) (p : Ref) (hp : p ≠ r) (hro : (w.handle r).role = .alice) (fits : q → StepFits r p w)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (c i j k : Nat) (lc : c < s.next) (li : i < s.next) (lj : j < s.next) (lk : k < s.next)
    (oc : c ∉ a.own) (oi : i ∉ a.own) (oj : j ∉ a.own) (ok : k ∉ a.own)
    (hc : s.cell c = some (.var (some (.obj (.ref a.obj)))))
    (v0 v1 v2 v3 : Bytes) (rest : List V)
    (hi : s.cell i = some (.list (rowV (8, v0) :: rowV (9, v1) :: rowV (10, v2) :: rowV (11, v3) :: rest)))
    (hn : s.cell j = some (.list [nat 8, nat 9, nat 10])) (t0 t1 t2 : Bytes)
    (hk : s.cell k = some (.list [textV t0, textV t1, textV t2])) (wide : q → v3.length = 1040)
    (L : PyBC.Env Obj) (seed key masks : Bytes)
    (b0 : L n!"self" = some (.obj (.ref c))) (b1 : L n!"new_store" = some (.obj (.path (.store p false))))
    (b2 : L n!"new_anchor" = some (.obj (.path (.anchor p false)))) (b3 : L n!"count" = some (nat 3))
    (b4 : L n!"rows" = some (.obj (.ref i))) (b5 : L n!"names" = some (.obj (.ref j)))
    (b6 : L n!"seed" = some (bytesV seed)) (b7 : L n!"key" = some (bytesV key)) (b8 : L n!"masks" = some (bytesV masks))
    (b9 : L n!"carrier" = some (nat 11)) (b10 : L n!"carrier_key" = some (bytesV v3))
    (b11 : L n!"identifiers" = some (.obj (.ref k))) :
    Done (EndsL q s.txns (do
        let label ← Host.Endpoint.successor r
        let x ← Host.attr r Host.Handle.role
        let k ← Host.attr r Host.Handle.dataKey
        let l ← Host.attr r Host.Handle.label
        let m ← Host.attr r Host.Handle.label
        Host.Endpoint.newStore r p seed label (some ⟨key, masks, m, 8⟩)
        Host.each (fun (_ : Unit) name => do let _ ← Host.Endpoint.takeChunk r name .ticket; pure ()) () [8, 9, 10, 11]
        Host.Endpoint.remember r true label (C.ticket x k l label [8, 9, 10] 11 v3) p
        pure (Sum.inr () : Option Host.Answer ⊕ Unit)) w (supply s.env)
      (fun o fl _ s2 w2 => Inner q r a n s w s2 w2 ∧ o = .inr () ∧ fl = .go ∧
        (∃ l t, RecOf r w2 (some ⟨true, l, t, p⟩)) ∧ (q → w2.store p = none ∧ w2.anchor p = none))
      (fun _ => Fell r a n s w))
      (evalSs (prims C (call C (d + 4)) .Endpoint_handOver y) 6 handOver_sc handOver_tail none L s) := by
  have k0 : Stop q (supply s.env) 0 r a n s w s w n x := ⟨h, hq, rfl, .refl f e, e.conn, hx⟩
  unfold handOver_tail
  resume k0
  ev []
  go
  calleeL raw_successor q C (d + 3) _ s w r a n m2 q2 f2 e2 (.obj (.ref k))
  rintro _ s3 l w3 h3 q3 ⟨rfl, p3⟩ run
  obtain ⟨rfl, small, hw⟩ := successor_ok run
  subst hw
  have k3 : Rest q (supply s3.env) 0 r a n s w3 s3 w3 := ⟨h3, q3, rfl, p3⟩
  have ln3 := p3.grow.next
  have hc3 := (p3.grow.cells c lc oc).trans hc
  have hi3 := (p3.grow.cells i li oi).trans hi
  have hn3 := (p3.grow.cells j lj oj).trans hn
  have hk3 := (p3.grow.cells k lk ok).trans hk
  clear run p3 h3 q3 e2 p2 f2 fs2 m2 q2 hc hi hn hk h hq
  generalize supply s3.env = u3 at k3 ⊢
  proceed k3
  go
  have small2 : (w3.handle r).label < 18446744073709551616 := by omega
  ev [ticketV, ticketFits]
  go
  ev [Option.bind_some, natsOf, Option.map_some, List.all_cons, List.all_nil]
  by_cases hw3 : v3.length = 1040
  rotate_left
  · go
    raises (.bind_raised (.bind_raised (.bind_raised (.refused fun g => hw3 (wide g))))), (by posts f2)
  go
  calleeL raw_newStore q C (d + 1) _ s3 w3 r a n2 m2 q2 f2 e2 p seed ((w3.handle r).label + 1)
    (some ⟨key, masks, (w3.handle r).label, 8⟩)
    (fun g x hx => ⟨(fits g).allotted, ((fits g).store x hx).1, ((fits g).store x hx).2.1⟩) (fun g => (fits g).free.stagedAnchor)
    (fun x hx => by injection hx with hx; subst hx; exact ⟨small2, rfl⟩)
    (fun j hj2 => by rw [p2.grow.txns]; exact hj j (Nat.le_trans ln3 hj2))
  rintro _ s4 _ w4 h4 q4 ⟨rfl, p4, side, -⟩ _
  have k4 : Rest q (supply s4.env) 0 r a n s w3 s4 w4 := ⟨h4, q4, rfl, Post.next p2 e2 p4⟩
  have ws : w4.store = w3.store := congrArg (·.store) side.rest
  have wa : w4.anchor = w3.anchor := congrArg (·.anchor) side.rest
  have hx4 : w4.store r = some x := by rw [ws, f.store]; exact hx
  have ln4 := Nat.le_trans ln3 p4.grow.next
  have hc4 := (p4.grow.cells c (by omega) oc).trans hc3
  have hi4 := (p4.grow.cells i (by omega) oi).trans hi3
  have hn4 := (p4.grow.cells j (by omega) oj).trans hn3
  have hk4 := (p4.grow.cells k (by omega) ok).trans hk3
  have free : q → w4.store p = none ∧ w4.anchor p = none := fun g => by rw [ws, wa]; exact ⟨(fits g).free.store, (fits g).free.anchor⟩
  rw [p2.grow.txns]
  clear side p4 h4 q4 e2 p2 f2 fs2 m2 q2 hc3 hi3 hn3 hk3 k3 ws wa ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
  generalize supply s4.env = u4 at k4 ⊢
  proceed k4
  simp only [each_more, each_end, tr]
  go
  ev [cut_first, List.take_succ_cons, List.take_zero, rowV]
  go
  have oa : ∀ j, s4.next ≤ j → j ∉ a.own := fun j hj h => by
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  here s5 hs5
  vars L5 hL
  have k5 : Rest q u4 0 r a n s w3 s5 w4 := by
    subst hs5; exact ⟨by go, by calm, by left, by posts f2⟩
  have hc5 : s5.cell c = some (.var (some (.obj (.ref a.obj)))) := by
    subst hs5; go
  have hk5 : s5.cell k = some (.list [textV t0, textV t1, textV t2]) := by subst hs5; go
  have hl5 : s5.cell s4.next = some (.list [rowV (8, v0), rowV (9, v1), rowV (10, v2), rowV (11, v3)]) := by subst hs5; go; rfl
  have ht5 : s5.cell (s4.next + 1) = some (.iterList s4.next 1) := by subst hs5; go
  have ln5 : s4.next + 1 < s5.next := by subst hs5; go; omega
  have d0 : L5 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, b0]
  have d1 : L5 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, b1]
  have d2 : L5 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, b2]
  have d3 : L5 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, b11]
  have d4 : L5 n!"label" = some (labelV ((w3.handle r).label + 1)) := by subst hL; simp only [bc]
  have d5 : L5 n!"ticket" = some (bytesV (C.ticket .alice (w3.handle r).dataKey (w3.handle r).label ((w3.handle r).label + 1) [8, 9, 10] 11 v3)) := by
    subst hL; simp only [bc]
  clear hs5 hL b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 hc4 hk4 hi4 hn4
  obtain ⟨w5, hw5⟩ : ∃ w5, w5 = w4 := ⟨_, rfl⟩
  have g5 : Taking r w4 w5 := by rw [hw5]; exact ⟨.refl r w4, rfl⟩
  rw [← hw5] at k5 ⊢
  clear hw5
  have ol := oa s4.next (Nat.le_refl _)
  have ot := oa (s4.next + 1) (by omega)
  have lt : s4.next < s4.next + 1 := Nat.lt_succ_self _
  have ge : s.next ≤ s4.next + 1 := by omega
  have ta : a.obj ≠ s4.next + 1 := by omega
  have ct : c ≠ s4.next + 1 := by omega
  have kt : k ≠ s4.next + 1 := by omega
  have lt' : s4.next ≠ s4.next + 1 := by omega
  generalize s4.next = l at *
  generalize l + 1 = t at *
  depart
  taking 8
  onto 2
  taking 9
  onto 3
  taking 10
  onto 4
  taking 11
  obtain ⟨text, join⟩ := join_texts t0 t1 t2
  calleeL raw_remember q C (d + 3) _ s6 w6 r a n2 m2 q2 f2 e2 true ((w3.handle r).label + 1) _ _ p k _ text (by omega) ok hk6 join small
  rintro _ s8 _ w8 h8 q8 ⟨rfl, p8, x1, x2, hx1, hr1, hx2, hr2⟩ run
  have side := (Side.remember true ((w3.handle r).label + 1) _ p).run run (.refl r w6)
  have p9 := Post.next p2 e2 p8
  have same : x.dev.record = none := by
    have := g6.2
    rw [hx4, f2.store, hx1] at this
    injection this with this
    exact this.symm.trans hr1
  go
  returns (.pure _), ⟨⟨p9, fun _ g => ?_⟩, rfl, rfl, ⟨_, _, x2, by rw [p8.files.store]; exact hx2, hr2⟩, fun g => ?_⟩
  · rw [hx, hx2] at g
    injection g with g
    rw [g, same] at hr2
    exact nomatch hr2
  · rw [side.store p hp, side.anchor p hp, g6.1.store p hp, g6.1.anchor p hp]
    exact free g

end BCRun
