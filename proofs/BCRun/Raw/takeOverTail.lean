import BCRun.Rolled
import BCRun.Stay
import BCRun.Raw.takeOverTest
import BCRun.Raw.handOverTail
import BCRun.Raw.successor
import BCRun.Raw.newStore
import BCRun.Raw.remember
import HostWidth

set_option autoImplicit false

/-! `Endpoint.take_over`: the statements that write the new store, from the reading of the named keys to the record. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The end of the block of `take_over` that writes the new store. -/
def takeOver_tail : Stmts :=
    (.cons (.assign (.cons (.name n!"chunks") .nil) (.comp .list (.call (.attr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute") (.cons (.const (.str n!"SELECT value FROM chunks WHERE name=?")) (.cons (.tuple (.cons (.name n!"name") .nil)) .nil)) [] .nil) n!"fetchone") .nil [] .nil) (.cons (.name n!"name") (.name n!"names") .nil .nil)))
    (.cons (.ite (.call (.name n!"any") (.cons (.genexp 2 Endpoint_takeOver_2_elt Endpoint_takeOver_2_gens) .nil) [] .nil)
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"a key the ticket names is not here whole and unused")) .nil) [n!"final"] (.cons (.const (.bool true)) .nil)))
     .nil)
     .nil)
    (.cons (.assign (.cons (.tuple (.cons (.name n!"seed") (.cons (.name n!"key") (.cons (.name n!"masks") .nil)))) .nil) (.call (.name n!"receipt_cut") (.cons (.attr (.name n!"self") n!"profile") (.cons (.call (.attr (.const (.bytes 1)) n!"join") (.cons (.genexp 3 Endpoint_takeOver_3_elt Endpoint_takeOver_3_gens) .nil) [] .nil) .nil)) [] .nil))
    (.cons (.assign (.cons (.name n!"receipt") .nil) (.call (.name n!"receipt_tags") (.cons (.attr (.name n!"self") n!"profile") (.cons (.name n!"key") (.cons (.name n!"masks") (.cons (.call (.name n!"receipt_parts") (.cons (.attr (.name n!"self") n!"profile") (.cons (.name n!"other") (.cons (.attr (.name n!"self") n!"session") (.cons (.name n!"label") (.cons (.name n!"seed") .nil))))) [] .nil) .nil)))) [] .nil))
    (.cons (.expr (.call (.attr (.name n!"self") n!"_new_store") (.cons (.name n!"new_store") (.cons (.name n!"new_anchor") (.cons (.name n!"seed") (.cons (.name n!"label") .nil)))) [] .nil))
    (.cons (.forIn (.name n!"name") (.name n!"names")
     (.cons (.expr (.call (.attr (.name n!"self") n!"_take_chunk") (.cons (.name n!"name") .nil) [n!"purpose"] (.cons (.const (.str n!"ticket")) .nil)))
     .nil))
    (.cons (.expr (.call (.attr (.name n!"self") n!"_remember") (.cons (.const (.str n!"taker")) (.cons (.name n!"label") (.cons (.name n!"identifiers") (.cons (.name n!"receipt") (.cons (.call (.attr (.call (.attr (.name n!"hashlib") n!"sha256") (.cons (.name n!"ticket") .nil) [] .nil) n!"digest") .nil [] .nil) (.cons (.name n!"new_store") (.cons (.name n!"new_anchor") .nil))))))) [] .nil))
    .nil)))))))

/-- The value of `execute("SELECT value ...").fetchone()`. -/
def optRow (o : Option Bytes) : V := match o with | none => noneV | some b => .tup [bytesV b]


theorem fetch_opt (o : Option Bytes) (c : V) (t : St) (i : Nat)
    (h : t.cell i = some (.cursor (List.map Val.tup (Option.map (fun b => [(Val.lit (.bytes (encB b)) : V)]) o).toList) c)) :
    methodCall.match_1 (fun _ => Res St) (some (Cell.cursor (List.map Val.tup (Option.map (fun b => [(Val.lit (.bytes (encB b)) : V)]) o).toList) c))
      (fun _ => (.ok (.lit .none), t)) (fun r rs n => (.ok r, t.setCell i (.cursor rs n))) (fun _ => odd "fetchone" t) = (.ok (optRow o), t.setCell i (.cursor [] c)) := by
  cases o with
  | some b => rfl
  | none =>
    have : t.setCell i (.cursor [] c) = t := by
      unfold St.setCell
      rw [Tree.set_get t.heap i (.cursor [] c) h]
    rw [this]; rfl

/-- `provision` checks the width of the seed before it writes anything. -/
theorem newStore_width {q : Prop} {r p : Ref} {w : World} {u : Supply} {x : Host.Store} {seed : Bytes} (hx : w.store r = some x)
    (h : ¬seed.length = 2272) (l : Nat) (o : Option Host.Opening) : Runs q (Host.Endpoint.newStore r p seed l o) w u .raised w u := by
  simp only [Host.Endpoint.newStore, Host.Sql.ask, Host.Sql.row, tr]
  refine .bind (.done (by val [hx])) (.bind .attr (.bind .attr (.bind .attr (.bind .attr (.bind_raised ?_)))))
  unfold Host.provision
  refine .bind (show Runs q (Host.access fun w => some ((), w)) w u (.ok ()) w u from .done rfl) ?_
  simp only [ne_eq, h, not_false_eq_true, ite_true]
  exact .bind_raised .raise

theorem Cleared.of {r : Ref} {a : Adr} {s0 s s' : St} (h : Cleared r a s s') (hw : s.world.store r = s0.world.store r)
    (hd : s.cell a.db = s0.cell a.db) : Cleared r a s0 s' := by
  obtain ⟨z, h1, h2, h3⟩ := h
  exact ⟨z, hw ▸ h1, h2, fun k => (h3 k).trans hd⟩

set_option hygiene false in
/-- One round of the loop: the chunk `$i` is taken. -/
local macro "taking" i:term : tactic => `(tactic| (
  proceed k5
  calleeL raw_takeChunk q C (d + 3) _ s5 w5 r a n2 m2 q2 f2 e2 $i .ticket
  rintro _ s6 z w6 h6 q6 ⟨rfl, p6⟩ run
  have g6 : Taking r w4 w6 := (Taking.takeChunk $i .ticket).run run g5
  have k6 : Rest q (supply s6.env) 0 r a n s w s6 w6 := ⟨h6, q6, rfl, Post.next p2 e2 p6⟩
  have hc6 := (p6.grow.cells c (by omega) oc).trans hc5
  have hk6 := (p6.grow.cells k (by omega) ok).trans hk5
  have hl6 := (p6.grow.cells j (by omega) oj).trans hl5
  have ht6 := (p6.grow.cells t (by omega) ot).trans ht5
  have ln6 := Nat.lt_of_lt_of_le ln5 p6.grow.next
  rw [p2.grow.txns]
  clear run h6 q6 p6 g5 k5 hc5 hk5 hl5 ht5
  clear e2 p2 f2 fs2 m2 q2 ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' ln5
  generalize supply s6.env = u6 at k6 ⊢
  proceed k6
  go))

set_option hygiene false in
/-- The iterator has given the name `$m`, the next call of `_take_chunk` is reached. -/
local macro "onto" m:term : tactic => `(tactic| (
  here s7 hs7
  vars L7 hL
  have k7 : Rest q u6 0 r a n s w s7 w6 := by
    subst hs7; exact ⟨by go, by calm, by left, p2.setCell t _ ge ot⟩
  have hc7 : s7.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; go
  have hk7 : s7.cell k = some (.list [textV t0, textV t1, textV t2]) := by subst hs7; go
  have hl7 : s7.cell j = some (.list [nat 8, nat 9, nat 10]) := by subst hs7; go
  have ht7 : s7.cell t = some (.iterList j $m) := by subst hs7; go
  have ln7 : t < s7.next := by subst hs7; go
  have e0 : L7 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, d0]
  have e1 : L7 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, d1]
  have e2' : L7 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, d2]
  have e3 : L7 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, d3]
  have e4 : L7 n!"label" = some (labelV ((w.handle r).label + 1)) := by subst hL; simp only [bc, d4]
  have e5 : L7 n!"receipt" = some (bytesV doc) := by subst hL; simp only [bc, d5]
  have e6 : L7 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, d6]
  depart
  clear k6 hs7 hL hc6 hk6 hl6 ht6 ln6 d0 d1 d2 d3 d4 d5 d6
  clear L5 s5 s6 w5
  revert k7 g6 hc7 hk7 hl7 ht7 ln7 e0 e1 e2' e3 e4 e5 e6
  revert L7 s7 u6 w6
  intro w5 u5 s5 L5 g5 k5 hc5 hk5 hl5 ht5 ln5 d0 d1 d2 d3 d4 d5 d6))

set_option hygiene false in
/-- `Post` from the beginning of the piece, for a written-out state after `resume`. -/
local macro "since" : term => `(PostM.next (c2 := 0) p2 e2 (by post e2, f2) (by omega))

theorem takeOver_tail_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n) (x : Host.Store)
    (hx : s.world.store r = some x) (p : Ref) (hp : p ≠ r)
    (fits : q → StepFits r p w) (shapes : q → Host.Shapes C)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none)
    (c b j k : Nat) (lc : c < s.next) (lb : b < s.next) (lj : j < s.next) (lk : k < s.next)
    (oc : c ∉ a.own) (oj : j ∉ a.own) (ok : k ∉ a.own)
    (hc : s.cell c = some (.var (some (.obj (.ref a.obj))))) (hb : s.cell b = some (.var (some (nat 1024))))
    (hn : s.cell j = some (.list [nat 8, nat 9, nat 10])) (t0 t1 t2 : Bytes)
    (hk : s.cell k = some (.list [textV t0, textV t1, textV t2])) (small : (w.handle r).label + 1 < 18446744073709551616)
    (L : PyBC.Env Obj) (ticket : Bytes)
    (b0 : L n!"self" = some (.obj (.ref c))) (b1 : L n!"new_store" = some (.obj (.path (.store p false))))
    (b2 : L n!"new_anchor" = some (.obj (.path (.anchor p false)))) (b3 : L n!"block" = some (.obj (.ref b)))
    (b4 : L n!"names" = some (.obj (.ref j))) (b5 : L n!"identifiers" = some (.obj (.ref k)))
    (b6 : L n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])))
    (b7 : L n!"label" = some (labelV ((w.handle r).label + 1))) (b8 : L n!"other" = some (strV n!"alice"))
    (b9 : L n!"ticket" = some (bytesV ticket)) :
    Done (EndsL q s.txns (do
        let chunks ← Host.mapEach (Host.Sql.chunk r) [8, 9, 10]
        if (chunks.any Option.isNone) then do
          let t24 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
          pure (Sum.inl t24)
        else do
          let pads := (chunks.map fun x => (x.getD []).take 1024).flatten
          let _ ← Host.Endpoint.newStore r p (C.secret pads) ((w.handle r).label + 1) none
          let _ ← Host.each (fun (_ : Unit) name => do let _ ← Host.Endpoint.takeChunk r name .ticket; pure ()) () [8, 9, 10]
          let _ ← Host.Endpoint.remember r false ((w.handle r).label + 1)
            (C.receipt .alice (C.receiptKey pads) (C.receiptMasks pads) (w.handle r).label ((w.handle r).label + 1) (C.secret pads)) p
          pure (Sum.inr () : Host.Answer ⊕ Unit)) w (supply s.env)
      (fun o fl _ s2 w2 => Post r a n s w s2 w2 ∧
        ((o = .inl ⟨.refused, []⟩ ∧ (∃ v, fl = .ret v ∧ AnswerV s s2 ⟨.refused, []⟩ v) ∧ Cleared r a s s2) ∨
         (o = .inr () ∧ fl = .go ∧ (∃ l t, RecOf r w2 (some ⟨false, l, t, p⟩)) ∧ (q → w2.store p = none ∧ w2.anchor p = none) ∧
          ∀ z, w2.store r = some z → ∀ c ∈ z.dev.chunks, c ∈ x.dev.chunks)))
      (fun _ => Fell r a n s w))
      (evalSs (prims C (call C (d + 4)) .Endpoint_takeOver y) 6 takeOver_sc takeOver_tail none L s) := by
  have k0 : Stop q (supply s.env) 0 r a n s w s w n x := ⟨h, hq, rfl, .refl f e, e.conn, hx⟩
  unfold takeOver_tail
  resume k0
  ev [Host.mapEach, Host.Sql.chunk, Host.Sql.ask]
  go
  simp only [tr]
  op e1
  tr1 [fs2, hx]
  go
  rw [fetch_opt _ _ _ _ (by go)]
  go
  op e3
  tr1 [fs2, hx]
  go
  rw [fetch_opt _ _ _ _ (by go)]
  go
  op e4
  tr1 [fs2, hx]
  go
  rw [fetch_opt _ _ _ _ (by go)]
  go
  here s3 hs3
  vars L3 hL
  have k3 : Stop q (supply s.env) 0 r a n s w s3 w n x := by
    subst hs3; exact ⟨by go, by calm, by left, by posts f2, by go, by go⟩
  have hc3 : s3.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs3; go
  have hb3 : s3.cell b = some (.var (some (nat 1024))) := by subst hs3; go
  have hn3 : s3.cell j = some (.list [nat 8, nat 9, nat 10]) := by subst hs3; go
  have hk3 : s3.cell k = some (.list [textV t0, textV t1, textV t2]) := by subst hs3; go
  have hl3 : s3.cell (s.next + 1) = some (.list [optRow (Host.dictGet x.dev.chunks 8), optRow (Host.dictGet x.dev.chunks 9),
      optRow (Host.dictGet x.dev.chunks 10)]) := by subst hs3; go
  have ln3 : s.next + 1 < s3.next := by subst hs3; go; omega
  have d0 : L3 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, b0]
  have d1 : L3 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, b1]
  have d2 : L3 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, b2]
  have d3 : L3 n!"block" = some (.obj (.ref b)) := by subst hL; simp only [bc, b3]
  have d4 : L3 n!"names" = some (.obj (.ref j)) := by subst hL; simp only [bc, b4]
  have d5 : L3 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, b5]
  have d6 : L3 n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])) := by subst hL; simp only [bc, b6]
  have d7 : L3 n!"label" = some (labelV ((w.handle r).label + 1)) := by subst hL; simp only [bc, b7]
  have d8 : L3 n!"other" = some (strV n!"alice") := by subst hL; simp only [bc, b8]
  have d9 : L3 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, b9]
  have d10 : L3 n!"chunks" = some (.obj (.ref (s.next + 1))) := by subst hL; simp only [bc]
  clear hs3 hL b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hc hb hn hk
  leave
  have in8 : ∀ v, Host.dictGet x.dev.chunks 8 = some v → ∃ y ∈ x.dev.chunks, y.2 = v := fun v h => by
    unfold Host.dictGet at h; obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.mp h; exact ⟨y, List.mem_of_find?_eq_some h1, h2⟩
  have in9 : ∀ v, Host.dictGet x.dev.chunks 9 = some v → ∃ y ∈ x.dev.chunks, y.2 = v := fun v h => by
    unfold Host.dictGet at h; obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.mp h; exact ⟨y, List.mem_of_find?_eq_some h1, h2⟩
  have in10 : ∀ v, Host.dictGet x.dev.chunks 10 = some v → ∃ y ∈ x.dev.chunks, y.2 = v := fun v h => by
    unfold Host.dictGet at h; obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.mp h; exact ⟨y, List.mem_of_find?_eq_some h1, h2⟩
  generalize Host.dictGet x.dev.chunks 8 = o8 at *
  generalize Host.dictGet x.dev.chunks 9 = o9 at *
  generalize Host.dictGet x.dev.chunks 10 = o10 at *
  resume k3
  ev [Endpoint_takeOver_2_gens]
  go
  obtain ⟨m, hm⟩ := any_list (C := C) (takeOver_gen2 C s3.next (s3.alloc (.iterList (s.next + 1) 0)) [optRow o8, optRow o9, optRow o10])
    (d + 3) Ops.isNone m2 (j := s.next + 1) (by omega) (by go) (by go) fun _ _ _ _ => rfl
  rw [hm]
  clear hm
  have none1 : ∀ o : Option Bytes, Ops.isNone (optRow o) = o.isNone := fun o => by cases o <;> rfl
  simp only [List.any_cons, List.any_nil, none1]
  go
  by_cases some3 : o8.isNone = true ∨ o9.isNone = true ∨ o10.isNone = true
  · go
    here s4 hs4
    have k4 : Stop q (supply s.env) 0 r a n s w s4 w n x := by
      subst hs4; exact ⟨by go, by calm, by left, since, by go, by go⟩
    have hc4 : s4.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs4; go
    clear hs4
    leave
    resume k4
    calleeL raw_refused q C (d + 3) _ s4 w r a n m2 q2 f2 e2 c hc4 _ _
    rintro v s5 _ w5 h5 q5 ⟨av, p5, cl⟩ _
    go
    returns (.pure _), ⟨Post.next p2 e2 p5, .inl ⟨rfl, ⟨v, rfl, av.of p2.grow.next⟩, cl.of (hw2.trans hx.symm) (ec2.trans e.conn.symm)⟩⟩
  obtain ⟨n8, n9, n10⟩ : ¬o8.isNone = true ∧ ¬o9.isNone = true ∧ ¬o10.isNone = true :=
    ⟨fun h => some3 (.inl h), fun h => some3 (.inr (.inl h)), fun h => some3 (.inr (.inr h))⟩
  rcases o8 with _ | v8
  · exact absurd rfl n8
  rcases o9 with _ | v9
  · exact absurd rfl n9
  rcases o10 with _ | v10
  · exact absurd rfl n10
  clear some3 n8 n9 n10 none1
  go
  ev [Endpoint_takeOver_3_gens]
  go
  obtain ⟨m1, hm⟩ := collect_list (C := C)
    (s := ((s3.alloc (.iterList (s.next + 1) 0)).setCell s3.next (.iterList (s.next + 1) m)).alloc (.iterList (s.next + 1) 0))
    (takeOver_gen3 C (s3.next + 1) b _ (by omega) (by have : b ≠ s3.next + 1 := by omega
                                                      have : b ≠ s3.next := by omega
                                                      go) [v8, v9, v10])
    (j := s.next + 1) (d + 3) (by go) (by omega) (by have : s.next + 1 ≠ s3.next + 1 := by omega
                                                     go; rfl) (by go)
  simp only [List.map_cons, List.map_nil] at hm
  rw [hm]
  clear hm
  have join : joinV false 1 [headOf (.tup [bytesV v8]), headOf (.tup [bytesV v9]), headOf (.tup [bytesV v10])] =
      some (bytesV [v8.take 1024, v9.take 1024, v10.take 1024].flatten) := by
    unfold joinV
    have e : decB 1 = [] := rfl
    simp only [headOf, bytesV, decB_encB, bytesOf_enc, e, List.mapM_cons, List.mapM_nil, Option.map, Bool.false_eq_true, ite_false,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  dsimp only
  rw [join]
  clear join
  go
  generalize hpads : [v8.take 1024, v9.take 1024, v10.take 1024].flatten = pads
  have small2 : (w.handle r).label < 18446744073709551616 := by omega
  by_cases np : pads.length = 3072
  rotate_left
  · go
    have nq : ¬q := fun g => np (by
      obtain ⟨_, i8, rfl⟩ := in8 _ rfl
      obtain ⟨_, i9, rfl⟩ := in9 _ rfl
      obtain ⟨_, i10, rfl⟩ := in10 _ rfl
      have i0 := ((fits g).store x (by rw [fs2, hw2])).2.2 _ i8
      have i1 := ((fits g).store x (by rw [fs2, hw2])).2.2 _ i9
      have i2 := ((fits g).store x (by rw [fs2, hw2])).2.2 _ i10
      rw [← hpads]
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_take, List.length_nil, i0, i1, i2]
      decide)
    raises (.bind_raised (.bind_raised (.bind_raised (.refused nq)))), (Post.fell since)
  go
  by_cases ns : (C.secret pads).length = 2272
  rotate_left
  · go
    raises (.bind_raised (newStore_width (by rw [fs2, hw2]) ns _ _)), (Post.fell since)
  go
  by_cases nr : (C.receiptKey pads).length = 736 ∧ (C.receiptMasks pads).length = 64
  rotate_left
  · go
    have nq : ¬q := fun g => nr ⟨(shapes g).receiptKey pads np, (shapes g).receiptMasks pads np⟩
    raises (.bind_raised (.bind_raised (.bind_raised (.refused nq)))), (Post.fell since)
  go
  here s5 hs5
  vars L5 hL
  have k5 : Rest q (supply s.env) 0 r a n s w s5 w := by
    subst hs5; exact ⟨by go, by calm, by left, since⟩
  have ln5 : s3.next < s5.next := by subst hs5; go; omega
  have hc5 : s5.cell c = some (.var (some (.obj (.ref a.obj)))) := by
    subst hs5; have : c ≠ s3.next + 1 := by omega
    have : c ≠ s3.next := by omega
    go
  have hn5 : s5.cell j = some (.list [nat 8, nat 9, nat 10]) := by
    subst hs5; have : j ≠ s3.next + 1 := by omega
    have : j ≠ s3.next := by omega
    go
  have hk5 : s5.cell k = some (.list [textV t0, textV t1, textV t2]) := by
    subst hs5; have : k ≠ s3.next + 1 := by omega
    have : k ≠ s3.next := by omega
    go
  have e0 : L5 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, d0]
  have e1 : L5 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, d1]
  have e2' : L5 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, d2]
  have e3 : L5 n!"names" = some (.obj (.ref j)) := by subst hL; simp only [bc, d4]
  have e4 : L5 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, d5]
  have e5 : L5 n!"label" = some (labelV ((w.handle r).label + 1)) := by subst hL; simp only [bc, d7]
  have e6 : L5 n!"receipt" = some (bytesV (C.receipt .alice (C.receiptKey pads) (C.receiptMasks pads) (w.handle r).label
      ((w.handle r).label + 1) (C.secret pads))) := by subst hL; simp only [bc]
  have e7 : L5 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, d9]
  have hxw : w.store r = some x := by rw [fs2, hw2]
  clear hs5 hL d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 hc3 hb3 hn3 hk3 hl3 in8 in9 in10 np ns nr
  leave
  generalize hdoc : C.receipt .alice (C.receiptKey pads) (C.receiptMasks pads) (w.handle r).label ((w.handle r).label + 1) (C.secret pads) = doc at *
  clear hdoc
  proceed k5
  calleeL raw_newStore q C (d + 1) _ s5 w r a n2 m2 q2 f2 e2 p (C.secret pads) ((w.handle r).label + 1) none
    (fun g x hx => ⟨(fits g).allotted, ((fits g).store x hx).1, ((fits g).store x hx).2.1⟩) (fun g => (fits g).free.stagedAnchor)
    (fun x hx => nomatch hx) (fun j hj2 => by rw [p2.grow.txns]; exact hj j (Nat.le_trans p2.grow.next hj2))
  rintro _ s4 _ w4 h4 q4 ⟨rfl, p4, side, -⟩ _
  have k4 : Rest q (supply s4.env) 0 r a n s w s4 w4 := ⟨h4, q4, rfl, Post.next p2 e2 p4⟩
  have ws : w4.store = w.store := congrArg (·.store) side.rest
  have wa : w4.anchor = w.anchor := congrArg (·.anchor) side.rest
  have hx4 : w4.store r = some x := by rw [ws]; exact hxw
  have ln4 := Nat.lt_of_lt_of_le ln5 p4.grow.next
  have hc4 := (p4.grow.cells c (by omega) oc).trans hc5
  have hl4 := (p4.grow.cells j (by omega) oj).trans hn5
  have hk4 := (p4.grow.cells k (by omega) ok).trans hk5
  have free : q → w4.store p = none ∧ w4.anchor p = none := fun g => by rw [ws, wa]; exact ⟨(fits g).free.store, (fits g).free.anchor⟩
  rw [p2.grow.txns]
  clear side p4 h4 q4 e2 p2 f2 fs2 m2 q2 hc5 hn5 hk5 k5 ws wa ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' ln5
  generalize supply s4.env = u4 at k4 ⊢
  proceed k4
  simp only [each_more, each_end, tr]
  go
  have oa : ∀ j, s4.next ≤ j → j ∉ a.own := fun j hj h => by
    simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  here s5 hs5
  vars L6 hL
  have k5 : Rest q u4 0 r a n s w s5 w4 := by
    subst hs5; exact ⟨by go, by calm, by left, since⟩
  have oc4 : c ≠ s4.next := by omega
  have ok4 : k ≠ s4.next := by omega
  have oj4 : j ≠ s4.next := by omega
  have hc5 : s5.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs5; go
  have hk5 : s5.cell k = some (.list [textV t0, textV t1, textV t2]) := by subst hs5; go
  have hl5 : s5.cell j = some (.list [nat 8, nat 9, nat 10]) := by subst hs5; go
  have ht5 : s5.cell s4.next = some (.iterList j 1) := by subst hs5; go
  have ln5 : s4.next < s5.next := by subst hs5; go; omega
  have d0 : L6 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, e0]
  have d1 : L6 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, e1]
  have d2 : L6 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, e2']
  have d3 : L6 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, e4]
  have d4 : L6 n!"label" = some (labelV ((w.handle r).label + 1)) := by subst hL; simp only [bc, e5]
  have d5 : L6 n!"receipt" = some (bytesV doc) := by subst hL; simp only [bc, e6]
  have d6 : L6 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, e7]
  clear hs5 hL e0 e1 e2' e3 e4 e5 e6 e7 hc4 hk4 hl4
  obtain ⟨w5, hw5⟩ : ∃ w5, w5 = w4 := ⟨_, rfl⟩
  have g5 : Taking r w4 w5 := by rw [hw5]; exact ⟨.refl r w4, rfl⟩
  rw [← hw5] at k5 ⊢
  clear hw5
  have ot := oa s4.next (Nat.le_refl _)
  have ge : s.next ≤ s4.next := by omega
  have ta : a.obj ≠ s4.next := by omega
  generalize s4.next = t at *
  depart
  taking 8
  onto 2
  taking 9
  onto 3
  taking 10
  obtain ⟨text, join⟩ := join_texts t0 t1 t2
  calleeL raw_remember q C (d + 3) _ s6 w6 r a n2 m2 q2 f2 e2 false ((w.handle r).label + 1) _ _ p k _ text (by omega) ok hk6 join small
  rintro _ s8 _ w8 h8 q8 ⟨rfl, p8, x1, x2, hx1, hr1, hx2, hr2⟩ run
  have side := (Side.remember false ((w.handle r).label + 1) _ p).run run (.refl r w6)
  have p9 := Post.next p2 e2 p8
  go
  returns (.pure _), ⟨p9, .inr ⟨rfl, rfl, ⟨_, _, x2, by rw [p8.files.store]; exact hx2, hr2⟩, fun g => ?_, fun z hz c hc => ?_⟩⟩
  · rw [side.store p hp, side.anchor p hp, g6.1.store p hp, g6.1.anchor p hp]
    exact free g
  · obtain ⟨z1, h1, -, -, k1⟩ := side.caps z hz
    obtain ⟨z0, h0, -, -, k0⟩ := g6.1.caps z1 h1
    rw [hx4] at h0; injection h0 with h0; subst h0
    exact k0 c (k1 c hc)

end BCRun
