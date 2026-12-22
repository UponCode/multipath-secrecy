import BCRun.Raw.takeOverTail
import BCRun.Raw.handOver

set_option autoImplicit false

/-! `Endpoint.take_over`: the statements that check the ticket, up to the reading of the named keys. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The statements of the block that checks the ticket. -/
def takeOver_block : Stmts :=
    (.cons (.ite (.boolop false (.cons (.compare (.attr (.name n!"self") n!"session_cap") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.name n!"carrier") [.ne] (.cons (.const (.int 11)) .nil)) .nil)))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"wrong carrier for this transition")) .nil) [] .nil))
     .nil)
     .nil)
    (.cons (.ite (.boolop false (.cons (.compare (.attr (.name n!"self") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.name n!"carrier") [.le] (.cons (.const (.int 10)) .nil)) .nil)))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"reserved rotation prefix")) .nil) [] .nil))
     .nil)
     .nil)
    (.cons (.assign (.cons (.name n!"chunk") .nil) (.call (.attr (.name n!"self") n!"_take_chunk") (.cons (.name n!"carrier") .nil) [n!"purpose"] (.cons (.const (.str n!"ticket")) .nil)))
    (.cons (.ite (.compare (.name n!"chunk") [.is] (.cons (.const .none) .nil))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"the key of the ticket is not here: unknown, or spent by an earlier check")) .nil) [] .nil))
     .nil)
     .nil)
    (.cons (.ite (.attr (.name n!"self") n!"stream")
     (.cons (.assign (.cons (.name n!"expected") .nil) (.call (.attr (.name n!"self") n!"_ticket") (.cons (.call (.attr (.name n!"self") n!"_successor") (.cons (.list .nil) .nil) [] .nil) (.cons (.list (.cons (.const (.int 8)) (.cons (.const (.int 9)) (.cons (.const (.int 10)) .nil)))) (.cons (.const (.int 11)) (.cons (.name n!"chunk") .nil)))) [n!"issuer"] (.cons (.const (.str n!"alice")) .nil)))
     (.cons (.ite (.not (.call (.attr (.name n!"hmac") n!"compare_digest") (.cons (.name n!"expected") (.cons (.name n!"ticket") .nil)) [] .nil))
      (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"noncanonical stream ticket")) (.cons (.const (.bool true)) .nil)) [] .nil))
      .nil)
      .nil)
     .nil))
     .nil)
    (.cons (.assign (.cons (.tuple (.cons (.name n!"cipher") (.cons (.name n!"claimed") .nil))) .nil) (.tuple (.cons (.subscript (.name n!"payload") (.slice .absent (.name n!"block"))) (.cons (.subscript (.name n!"payload") (.slice (.name n!"block") .absent)) .nil))))
    (.cons (.ite (.boolop false (.cons (.not (.attr (.name n!"self") n!"stream")) (.cons (.not (.call (.attr (.name n!"hmac") n!"compare_digest") (.cons (.call (.attr (.attr (.name n!"self") n!"data_hash") n!"tag") (.cons (.subscript (.name n!"chunk") (.slice (.name n!"block") .absent)) (.cons (.name n!"cipher") .nil)) [] .nil) (.cons (.name n!"claimed") .nil)) [] .nil)) .nil)))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"the tag of the ticket is wrong")) .nil) [] .nil))
     .nil)
     .nil)
    (.cons (.assign (.cons (.name n!"text") .nil) (.call (.name n!"xor_bytes") (.cons (.name n!"cipher") (.cons (.subscript (.name n!"chunk") (.slice .absent (.name n!"block"))) .nil)) [] .nil))
    (.cons (.assign (.cons (.name n!"head") .nil) (.call (.name n!"len") (.cons (.name n!"CONTROL_PREFIX") .nil) [] .nil))
    (.cons (.assign (.cons (.name n!"fields") .nil) (.subscript (.name n!"text") (.slice (.binop .add (.name n!"head") (.const (.int 2))) .absent)))
    (.cons (.assign (.cons (.name n!"names") .nil) (.comp .list (.call (.attr (.name n!"int") n!"from_bytes") (.cons (.subscript (.name n!"fields") (.slice (.binop .add (.const (.int 19)) (.binop .mult (.const (.int 4)) (.name n!"index"))) (.binop .add (.const (.int 23)) (.binop .mult (.const (.int 4)) (.name n!"index"))))) (.cons (.const (.str n!"big")) .nil)) [] .nil) (.cons (.name n!"index") (.call (.name n!"range") (.cons (.name n!"count") .nil) [] .nil) .nil .nil)))
    (.cons (.assign (.cons (.name n!"identifiers") .nil) (.comp .list (.binop .mod (.const (.str n!"%s-%08x")) (.tuple (.cons (.call (.attr (.attr (.name n!"self") n!"session") n!"hex") .nil [] .nil) (.cons (.name n!"name") .nil)))) (.cons (.name n!"name") (.name n!"names") .nil .nil)))
    (.cons (.assign (.cons (.name n!"label") .nil) (.call (.attr (.name n!"self") n!"_successor") (.cons (.name n!"identifiers") .nil) [] .nil))
    (.cons (.ite (.boolop true (.cons (.compare (.subscript (.name n!"text") (.slice .absent (.name n!"head"))) [.ne] (.cons (.name n!"CONTROL_PREFIX") .nil)) (.cons (.compare (.subscript (.name n!"text") (.name n!"head")) [.ne] (.cons (.name n!"CONTROL_VERSION") .nil)) (.cons (.compare (.subscript (.name n!"text") (.binop .add (.name n!"head") (.const (.int 1)))) [.ne] (.cons (.name n!"PURPOSE_TICKET") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 0))) [.ne] (.cons (.subscript (.name n!"ROLLOVER_CODES") (.attr (.attr (.name n!"self") n!"profile") n!"name")) .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 1))) [.ne] (.cons (.subscript (.name n!"ROLE_CODES") (.name n!"other")) .nil)) (.cons (.compare (.subscript (.name n!"fields") (.slice (.const (.int 2)) (.const (.int 10)))) [.ne] (.cons (.attr (.name n!"self") n!"session") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.slice (.const (.int 10)) (.const (.int 18)))) [.ne] (.cons (.name n!"label") .nil)) (.cons (.compare (.subscript (.name n!"fields") (.const (.int 18))) [.ne] (.cons (.name n!"count") .nil)) (.cons (.call (.name n!"any") (.cons (.subscript (.name n!"fields") (.slice (.binop .add (.const (.int 19)) (.binop .mult (.const (.int 4)) (.name n!"count"))) .absent)) .nil) [] .nil) (.cons (.compare (.name n!"names") [.ne] (.cons (.call (.name n!"sorted") (.cons (.call (.name n!"set") (.cons (.name n!"names") .nil) [] .nil) .nil) [] .nil) .nil)) (.cons (.call (.name n!"any") (.cons (.genexp 1 Endpoint_takeOver_1_elt Endpoint_takeOver_1_gens) .nil) [] .nil) .nil))))))))))))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"the block is not a ticket of this session and version")) .nil) [] .nil))
     .nil)
     .nil)
    (.cons (.ite (.boolop false (.cons (.compare (.attr (.name n!"self") n!"rotation_starts") [.isNot] (.cons (.const .none) .nil)) (.cons (.compare (.name n!"names") [.ne] (.cons (.list (.cons (.const (.int 8)) (.cons (.const (.int 9)) (.cons (.const (.int 10)) .nil)))) .nil)) .nil)))
     (.cons (.ret (.call (.name n!"refused") (.cons (.const (.str n!"unexpected rotation prefix")) .nil) [] .nil))
     .nil)
     .nil)
    takeOver_tail)))))))))))))))

theorem dictGet_mem {d : List (Nat × Bytes)} {i : Nat} {c : Bytes} (h : Host.dictGet d i = some c) : (i, c) ∈ d := by
  unfold Host.dictGet at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨j, b⟩, h1, h2⟩ := h
  have := List.find?_some h1
  simp only [decide_eq_true_eq] at this
  subst this h2
  exact List.mem_of_find?_eq_some h1

theorem SameConf.takeChunk {r : Ref} (i : Nat) (p : Host.Purpose) : SameConf r (Host.Endpoint.takeChunk r i p) := by
  refine .ite .raise (.bind (.ask _ _) fun x => ?_)
  cases x with
  | none => exact .pure _
  | some x => exact .bind (.setDev _ _) fun _ => .pure _

/-- A store in which the taken chunk is missing is another store. -/
theorem Taken.other {r : Ref} {a : Adr} {i : Nat} {s s' s2 : St} {c : Bytes} (t : Taken r a i s s' (some c))
    (sub : ∀ z2, s2.world.store r = some z2 → ∀ z, s'.world.store r = some z → ∀ x ∈ z2.dev.chunks, x ∈ z.dev.chunks) :
    s2.world.store r ≠ s.world.store r := by
  obtain ⟨z, h1, h2, -, h4⟩ := t
  intro h
  have := sub z (h.trans h1) _ (h4 c rfl) _ (dictGet_mem h2)
  simp [Host.dictPop] at this

/-- The answer `refused` before a chunk was taken. -/
theorem Cleared.real {q : Prop} {r : Ref} {a : Adr} {n : Nat} {s s' s2 : St} (k : Cleared r a s' s2)
    (w : s'.world.store r = s.world.store r) (c : s'.cell a.db = some (.conn (.store r) true n)) :
    q → s2.world.store r = s.world.store r → s2.cell a.db = some (.conn (.store r) true n) := by
  obtain ⟨z, h1, h2, h3⟩ := k
  intro _ h
  rw [h3 ?_]
  · exact c
  · rw [h2, ← w, h1] at h
    injection h with h
    rw [← h]

/-- The answer `refused` after the chunk of the ticket was taken. -/
theorem Cleared.spent {q : Prop} {P : Prop} {r : Ref} {a : Adr} {i : Nat} {s s1 s' s2 : St} {c : Bytes} (k : Cleared r a s' s2)
    (t : Taken r a i s s1 (some c)) (w : s'.world.store r = s1.world.store r) : q → s2.world.store r = s.world.store r → P := by
  obtain ⟨z, h1, h2, h3⟩ := k
  intro _ h
  refine absurd h (t.other fun z2 hz2 z1 hz1 x hx => ?_)
  rw [h2] at hz2; injection hz2 with hz2; subst hz2
  rw [← w, h1] at hz1; injection hz1 with hz1; subst hz1
  exact hx

theorem setIntent_refused {q : Prop} (nq : ¬q) (r : Ref) (w : World) (u : Supply) {A : Type} (g : Unit → Host.M A) :
    Runs q (Host.Sql.setIntent r none >>= g) w u .raised w u := .bind_raised (.refused nq)

/-- The rest of the check may fail at its first statement on the store if the run is not undisturbed. -/
theorem check_refused {q : Prop} (nq : ¬q) (r : Ref) (w : World) (u : Supply) (other : Host.Role) (names : List Nat) (text : Bytes)
    {A : Type} (v : A) (g : Nat → List (Option Bytes) → Host.M A) :
    Runs q (do
      let label ← Host.Endpoint.successor r
      let x ← Host.attr r Host.Handle.label
      let m ← Host.attr r Host.Handle.role
      let t ← Host.ticketTest m other x label 3 names text
      if t = true then do
        Host.Sql.setIntent r none
        pure v
      else if ¬names = [8, 9, 10] then do
        Host.Sql.setIntent r none
        pure v
      else do
        let cs ← Host.mapEach (Host.Sql.chunk r) names
        g label cs) w u .raised w u := by
  obtain ⟨x, h, rfl | ⟨l, rfl⟩⟩ := successor_runs q r w u
  · exact .bind_raised h
  refine .bind h (.bind .attr (.bind .attr ?_))
  obtain ⟨t, ht⟩ | ht := Host.ticketTest_pure (w.handle r).role other (w.handle r).label l 3 names text
  · rw [ht]
    refine .bind (.pure _) ?_
    split
    · exact setIntent_refused nq _ _ _ _
    split
    · exact setIntent_refused nq _ _ _ _
    · next hn =>
      rw [Decidable.not_not.mp hn]
      exact .bind_raised (.bind_raised (.bind_raised (.refused nq)))
  · rw [ht]
    exact .bind_raised .raise

set_option hygiene false in
/-- `Post` from the beginning of the piece, for a written-out state after `proceed`. -/
local macro "since" : term => `(PostM.next (c2 := 0) p2 e2 (by post e2, f2) (by omega))

set_option maxHeartbeats 8000000 in
theorem takeOver_block_run (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n) (x : Host.Store)
    (hx : s.world.store r = some x) (p : Ref) (hp : p ≠ r) (hro : (w.handle r).role = .bob)
    (fits : q → StepFits r p w) (shapes : q → Host.Shapes C)
    (hj : ∀ j, s.next ≤ j → s.txns.lookup j = none) (hd : ∀ j, s.next ≤ j → j ∉ a.own)
    (c b : Nat) (lc : c < s.next) (lb : b < s.next) (oc : c ∉ a.own) (ob : b ∉ a.own)
    (hc : s.cell c = some (.var (some (.obj (.ref a.obj))))) (hb : s.cell b = some (.var (some (nat 1024))))
    (L : PyBC.Env Obj) (ticket : Bytes) (carrier : Nat) (payload : Bytes) (long : payload.length = 1040)
    (b0 : L n!"self" = some (.obj (.ref c))) (b1 : L n!"new_store" = some (.obj (.path (.store p false))))
    (b2 : L n!"new_anchor" = some (.obj (.path (.anchor p false)))) (b3 : L n!"block" = some (.obj (.ref b)))
    (b4 : L n!"carrier" = some (nat carrier)) (b5 : L n!"payload" = some (bytesV payload))
    (b6 : L n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])))
    (b7 : L n!"other" = some (strV n!"alice")) (b8 : L n!"ticket" = some (bytesV ticket)) (b9 : L n!"count" = some (nat 3)) :
    Done (EndsL q s.txns (do
            if (decide (carrier ≠ 11)) then do
              let t16 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
              pure (Sum.inl t16)
            else do
              if (decide (carrier ≤ 10)) then do
                let t17 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                pure (Sum.inl t17)
              else do
                let chunk ← Host.Endpoint.takeChunk r carrier .ticket
                match chunk with
                | none => do
                  let t19 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                  pure (Sum.inl t19)
                | some chunk => do
                  let after ← Host.Endpoint.successor r
                  let k ← Host.attr r Host.Handle.dataKey
                  let old ← Host.attr r Host.Handle.label
                  let expected := C.ticket .alice k old after [8,9,10] 11 chunk
                  if (!(decide (expected = ticket))) then do
                    let t20 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                    pure (Sum.inl t20)
                  else do
                    let text := Host.xorBytes (payload.take 1024) (chunk.take 1024)
                    let names := (List.range 3).map fun i => Host.number (Host.slice text (27+4*i) (31+4*i))
                    let label ← Host.Endpoint.successor r
                    let t21 ← (do let old ← Host.attr r Host.Handle.label; let me ← Host.attr r Host.Handle.role; Host.ticketTest me (w.handle r).role.other old label 3 names text)
                    if t21 then do
                      let t22 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                      pure (Sum.inl t22)
                    else do
                      if (decide (names ≠ [8, 9, 10])) then do
                        let t23 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                        pure (Sum.inl t23)
                      else do
                        let chunks ← Host.mapEach (Host.Sql.chunk r) names
                        if (chunks.any Option.isNone) then do
                          let t24 ← (do Host.Sql.setIntent r none; pure (Host.Answer.mk .refused []))
                          pure (Sum.inl t24)
                        else do
                          let pads := (chunks.map fun x => (x.getD []).take 1024).flatten
                          let _ ← Host.Endpoint.newStore r p (C.secret pads) label none
                          let _ ← Host.each (fun (_ : Unit) name => do let _ ← Host.Endpoint.takeChunk r name .ticket; pure ()) () names
                          let _ ← Host.Endpoint.remember r false label
                            (C.receipt .alice (C.receiptKey pads) (C.receiptMasks pads) old label (C.secret pads)) p
                          pure (Sum.inr () : Host.Answer ⊕ Unit)) w (supply s.env)
      (fun o fl _ s2 w2 => Inner q r a n s w s2 w2 ∧
        ((o = .inl ⟨.refused, []⟩ ∧ ∃ v, fl = .ret v ∧ AnswerV s s2 ⟨.refused, []⟩ v) ∨
         (o = .inr () ∧ fl = .go ∧ (∃ l t, RecOf r w2 (some ⟨false, l, t, p⟩)) ∧ (q → w2.store p = none ∧ w2.anchor p = none))))
      (fun _ => Fell r a n s w))
      (evalSs (prims C (call C (d + 4)) .Endpoint_takeOver y) 6 takeOver_sc takeOver_block none L s) := by
  unfold takeOver_block
  simp only [← takeOver_cond.eq_1]
  have e0 := e
  parts e
  have fs := f.store
  ev [h]
  simp only [tr]
  go
  by_cases h1 : carrier = 11
  rotate_left
  · go
    rw [refused_args]
    ev [Nat.sub_self, List.drop_zero]
    calleeL raw_refused q C (d + 3) _ s w r a n h hq f e0 c hc _ _
    rintro v s5 _ w5 h5 q5 ⟨av, p5, cl⟩ _
    go
    returns (.pure _), ⟨⟨p5, cl.real rfl e0.conn⟩, .inl ⟨rfl, v, rfl, av⟩⟩
  subst h1
  go
  calleeL raw_takeChunkMore q C (d + 3) _ s w r a n h hq f e0 11 .ticket
  rintro _ s1 o w1 h1 q1 ⟨rfl, p1, t1⟩ run
  have k1 : Rest q (supply s1.env) 0 r a n s w s1 w1 := ⟨h1, q1, rfl, p1⟩
  have g1 : Taking r w w1 := (Taking.takeChunk 11 .ticket).run run ⟨.refl r w, rfl⟩
  have c1 : config (w1.handle r) = config (w.handle r) := (SameConf.takeChunk 11 .ticket).run run (fun h => nomatch h)
  have hc1 := (p1.grow.cells c lc oc).trans hc
  have hb1 := (p1.grow.cells b lb ob).trans hb
  clear run h1 q1
  rcases o with _ | v
  · go
    obtain ⟨z, z1, -, z3, -⟩ := t1
    obtain ⟨z4, z5⟩ := z3 rfl
    have f1 := p1.files
    have e1 := p1.at (z5.trans e0.conn)
    have m1 := k1.live
    ev [optV]
    go
    rw [refused_args]
    ev [Nat.sub_self, List.drop_zero]
    rw [← p1.grow.txns]
    calleeL raw_refused q C (d + 3) _ s1 w1 r a n m1 k1.quiet f1 e1 c hc1 _ _
    rintro v s5 _ w5 h5 q5 ⟨av, p5, cl⟩ _
    go
    returns (.pure _), ⟨⟨Post.next p1 e1 p5, cl.real (by rw [z4]) e1.conn⟩, .inl ⟨rfl, v, rfl, av.of p1.grow.next⟩⟩
  go
  have in11 : ∀ g : q, v.length = 1040 := fun g => by
    obtain ⟨z, z1, z2, -⟩ := t1
    rw [hx] at z1; injection z1 with z1; subst z1
    exact ((fits g).store x (by rw [fs]; exact hx)).2.2 _ (dictGet_mem z2)
  have fits1 : q → StepFits r p w1 := fun g => by
    have k := fits g
    refine ⟨⟨(g1.1.store p hp).trans k.free.store, (congrFun g1.1.staged p).trans k.free.staged,
      (g1.1.anchor p hp).trans k.free.anchor, (congrFun g1.1.stagedAnchor p).trans k.free.stagedAnchor⟩, ?_, fun z hz => ?_⟩
    · rw [config_label c1, config_depth c1, config_startCap c1, config_sessionCap c1]; exact k.allotted
    · obtain ⟨x0, h0, a, b, d⟩ := g1.1.caps z hz
      obtain ⟨a1, b1, c1⟩ := k.store x0 h0
      exact ⟨a ▸ a1, b ▸ b1, fun c hc => c1 c (d c hc)⟩
  have f1 := k1.post.files
  proceed k1
  ev [optV]
  go
  here s2 hs2
  vars L2 hL
  have k2 : Rest q (supply s1.env) 0 r a n s w s2 w1 := by
    subst hs2; exact ⟨by go, by calm, by left, PostM.next (c2 := 0) p2 e2 (by post e2, f2) (by omega)⟩
  have ln2' : s.next ≤ s2.next := k2.post.grow.next
  have hc2 := (k2.post.grow.cells c lc oc).trans hc
  have hb2 := (k2.post.grow.cells b lb ob).trans hb
  have b0 : L2 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, b0]
  have b1 : L2 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, b1]
  have b2 : L2 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, b2]
  have b3 : L2 n!"block" = some (.obj (.ref b)) := by subst hL; simp only [bc, b3]
  have b4 : L2 n!"chunk" = some (bytesV v) := by subst hL; simp only [bc]
  have b5 : L2 n!"payload" = some (bytesV payload) := by subst hL; simp only [bc, b5]
  have b6 : L2 n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])) := by subst hL; simp only [bc, b6]
  have b7 : L2 n!"other" = some (strV n!"alice") := by subst hL; simp only [bc, b7]
  have b8 : L2 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, b8]
  have b9 : L2 n!"count" = some (nat 3) := by subst hL; simp only [bc, b9]
  have ro : (w1.handle r).role = .bob := (config_role c1).trans hro
  clear hs2 hL hc1 hb1 p1 c1
  depart
  clear k1
  proceed k2
  calleeL raw_successor q C (d + 3) _ s2 w1 r a n2 m2 q2 f2 e2 _
  rintro _ s3 l w3 h3 q3 ⟨rfl, p3⟩ run
  obtain ⟨rfl, small, hw⟩ := successor_ok run
  subst hw
  have k3 : Rest q (supply s3.env) 0 r a n s w s3 w3 := ⟨h3, q3, rfl, Post.next p2 e2 p3⟩
  have hc3 := (p3.grow.cells c (by omega) oc).trans hc2
  have hb3 := (p3.grow.cells b (by omega) ob).trans hb2
  have ln3 := Nat.le_trans ln2' p3.grow.next
  rw [p2.grow.txns]
  clear run p3 h3 q3 e2 p2 f2 fs2 m2 q2 hc2 hb2 ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' ln2' k2
  generalize supply s3.env = u3 at k3 ⊢
  proceed k3
  go
  ev [list_three]
  go
  ev [ticketV, ticketFits]
  go
  ev [Option.bind_some, natsOf, Option.map_some, List.all_cons, List.all_nil]
  have small2 : (w3.handle r).label < 18446744073709551616 := by omega
  by_cases tk : C.ticket .alice (w3.handle r).dataKey (w3.handle r).label ((w3.handle r).label + 1) [8, 9, 10] 11 v = ticket
  rotate_left
  · go
    by_cases wide : v.length = 1040
    rotate_left
    · go
      raises (setIntent_refused (fun g => wide (in11 g)) _ _ _ _), (Post.fell since)
    go
    rw [refused_args2]
    ev [show 3 - 2 = 1 from rfl, List.drop_succ_cons, List.drop_nil]
    here s4 hs4
    have k4 : Rest q u3 0 r a n s w s4 w3 := by subst hs4; exact ⟨by go, by calm, by left, since⟩
    have hc4 : s4.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs4; go
    clear hs4
    depart
    clear k3
    proceed k4
    calleeL raw_refused q C (d + 3) _ s4 w3 r a n2 m2 q2 f2 e2 c hc4 _ _
    rintro v s5 _ w5 h5 q5 ⟨av, p5, cl⟩ _
    go
    returns (.pure _), ⟨⟨Post.next p2 e2 p5, cl.spent t1 (by rw [← f2.store, f1.store])⟩, .inl ⟨rfl, v, rfl, av.of p2.grow.next⟩⟩
  go
  by_cases wide : v.length = 1040
  rotate_left
  · go
    raises (check_refused (fun g => wide (in11 g)) _ _ _ _ _ _ _ _), (Post.fell since)
  go
  have cut : ∀ b : Bytes, Host.slice b 0 1024 = b.take 1024 := fun b => by simp [Host.slice]
  simp only [cut, decB_encB]
  generalize htext : Host.xorBytes (payload.take 1024) (v.take 1024) = text
  have lt : text.length = 1024 := by
    rw [← htext]; simp only [Host.xorBytes, List.length_zipWith, List.length_take, long, wide]; decide
  have three : (List.range 3).map (fun i => Host.number (Host.slice text (27 + 4 * i) (31 + 4 * i))) =
    [Host.number (Host.slice text 27 31), Host.number (Host.slice text 31 35), Host.number (Host.slice text 35 39)] := rfl
  rw [three, ite_eq_left (show (payload.take 1024).length = (v.take 1024).length by simp only [List.length_take, long, wide])]
  clear three htext
  go
  generalize hm0 : Host.number (Host.slice text 27 31) = m0
  generalize hm1 : Host.number (Host.slice text 31 35) = m1
  generalize hm2 : Host.number (Host.slice text 35 39) = m2'
  have pre : (decB 362027847734348).length = 6 := rfl
  have rest : Host.slice text (6 + 2) 1024 = text.drop 8 := by
    simp only [Host.slice]
    rw [List.take_of_length_le (by rw [List.length_drop, lt]; decide)]
  simp only [pre, rest, show List.map nat (List.range 3) = [nat 0, nat 1, nat 2] from rfl]
  go
  have sl : ∀ i j, Host.slice (text.drop 8) i j = Host.slice text (8 + i) (8 + j) := fun i j => by
    simp only [Host.slice, List.drop_drop, Nat.add_sub_add_left]
  simp only [sl, Nat.reduceAdd, hm0, hm1, hm2]
  here s4 hs4
  vars L4 hL
  have g4 : Grow [] s3 s4 := by
    subst hs4
    repeat first
      | refine Grow.setCell ?_ _ _ (.inl (by omega))
      | refine Grow.alloc ?_ _
    exact Grow.refl _ _
  have k4 : Rest q u3 0 r a n s w s4 w3 := by
    have g5 := p2.grow0 g4 (by subst hs4; simp only [bc])
    have he : s4.env = s3.env := by subst hs4; simp only [bc]
    have hm : s4.mode = .live := by subst hs4; simp only [bc, m2]
    exact ⟨hm, by rw [he]; exact q2, by rw [he]; exact u2, g5⟩
  have ln4 : s3.next + 1 + 1 + 1 + 1 < s4.next := by subst hs4; go; omega
  have hc4 := (g4.cells c (by omega) (by simp)).trans hc3
  have hb4 := (g4.cells b (by omega) (by simp)).trans hb3
  have hj4 : s4.cell (s3.next + 1 + 1) = some (.list ([m0, m1, m2'].map nat)) := by subst hs4; go
  have hk4 : ∃ t0 t1 t2, s4.cell (s3.next + 1 + 1 + 1 + 1) = some (.list [textV t0, textV t1, textV t2]) := by
    subst hs4; exact ⟨_, _, _, by go; rfl⟩
  have b0 : L4 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, b0]
  have b1 : L4 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, b1]
  have b2 : L4 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, b2]
  have b3 : L4 n!"block" = some (.obj (.ref b)) := by subst hL; simp only [bc, b3]
  have b4 : L4 n!"text" = some (bytesV text) := by subst hL; simp only [bc]
  have b5 : L4 n!"head" = some (nat 6) := by subst hL; simp only [bc]
  have b6 : L4 n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])) := by subst hL; simp only [bc, b6]
  have b7 : L4 n!"other" = some (strV n!"alice") := by subst hL; simp only [bc, b7]
  have b8 : L4 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, b8]
  have b9 : L4 n!"count" = some (nat 3) := by subst hL; simp only [bc, b9]
  have b10 : L4 n!"fields" = some (bytesV (text.drop 8)) := by subst hL; simp only [bc]
  have b11 : L4 n!"names" = some (.obj (.ref (s3.next + 1 + 1))) := by subst hL; simp only [bc]
  have b12 : L4 n!"identifiers" = some (.obj (.ref (s3.next + 1 + 1 + 1 + 1))) := by subst hL; simp only [bc]
  clear g4 hs4 hL hc3 hb3 hm0 hm1 hm2 pre rest sl cut wide
  obtain ⟨t0, t1', t2, hk4⟩ := hk4
  have lj : s3.next + 1 + 1 < s4.next := by omega
  have ge : s.next ≤ s3.next + 1 + 1 := by omega
  have gk : s.next ≤ s3.next + 1 + 1 + 1 + 1 := by omega
  generalize s3.next + 1 + 1 + 1 + 1 = k at *
  generalize s3.next + 1 + 1 = j at *
  depart
  clear k3
  proceed k4
  calleeL raw_successor q C (d + 3) _ s4 w3 r a n2 m2 q2 f2 e2 _
  rintro _ s5 l w5 h5 q5 ⟨rfl, p5⟩ run
  obtain ⟨rfl, -, hw⟩ := successor_ok run
  subst hw
  have k5 : Rest q (supply s5.env) 0 r a n s w s5 w5 := ⟨h5, q5, rfl, Post.next p2 e2 p5⟩
  have hc5 := (p5.grow.cells c (by omega) oc).trans hc4
  have hb5 := (p5.grow.cells b (by omega) ob).trans hb4
  have hj5 := (p5.grow.cells j (by omega) (hd j ge)).trans hj4
  have hk5 := (p5.grow.cells k (by omega) (hd k gk)).trans hk4
  have ln5 := Nat.lt_of_lt_of_le ln4 p5.grow.next
  have lj5 := Nat.lt_of_lt_of_le lj p5.grow.next
  rw [p2.grow.txns]
  clear run p5 h5 q5 e2 p2 f2 fs2 m2 q2 hc4 hb4 hj4 hk4 ln2 u2 ec2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2' k4
  generalize supply s5.env = u5 at k5 ⊢
  proceed k5
  go
  obtain ⟨t, s6, ht, tr6, g6, sw, se, h6⟩ := ticket_test C d y s5 r (w5.handle r) a c j m2 hc5 e2.obj ro ((w5.handle r).label + 1) text
    [m0, m1, m2'] hj5 (by omega) lj5 e2.obj_lt lt (by omega) small (PyBC.Env.set L4 n!"label" (some (labelV ((w5.handle r).label + 1))))
    (by simp only [bc, b0]) (by simp only [bc, b4]) (by simp only [bc, b5]) (by simp only [bc, b10]) (by simp only [bc, b7])
    (by simp only [bc]) (by simp only [bc, b9]) (by simp only [bc, b11])
  simp only [labelV, bytesV] at ht
  rw [ht]
  rw [show Host.Role.bob.other = .alice from rfl, tr6]
  clear ht tr6
  have k6 : Rest q u5 0 r a n s w s6 w5 := ⟨h6, by rw [se]; exact q2, by rw [se]; exact u2, p2.grow0 g6 sw⟩
  have hc6 := (g6.cells c (by omega) (by simp)).trans hc5
  have hb6 := (g6.cells b (by omega) (by simp)).trans hb5
  have hj6 := (g6.cells j (by omega) (by simp)).trans hj5
  have hk6 := (g6.cells k (by omega) (by simp)).trans hk5
  have ln6 := Nat.lt_of_lt_of_le ln5 g6.next
  have lj6 := Nat.lt_of_lt_of_le lj5 g6.next
  generalize hL : PyBC.Env.set L4 n!"label" _ = L5
  have b0 : L5 n!"self" = some (.obj (.ref c)) := by subst hL; simp only [bc, b0]
  have b1 : L5 n!"new_store" = some (.obj (.path (.store p false))) := by subst hL; simp only [bc, b1]
  have b2 : L5 n!"new_anchor" = some (.obj (.path (.anchor p false))) := by subst hL; simp only [bc, b2]
  have b3 : L5 n!"block" = some (.obj (.ref b)) := by subst hL; simp only [bc, b3]
  have b4 : L5 n!"label" = some (labelV ((w5.handle r).label + 1)) := by subst hL; simp only [bc]
  have b6 : L5 n!"refused" = some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false])) := by subst hL; simp only [bc, b6]
  have b7 : L5 n!"other" = some (strV n!"alice") := by subst hL; simp only [bc, b7]
  have b8 : L5 n!"ticket" = some (bytesV ticket) := by subst hL; simp only [bc, b8]
  have b9 : L5 n!"names" = some (.obj (.ref j)) := by subst hL; simp only [bc, b11]
  have b10 : L5 n!"identifiers" = some (.obj (.ref k)) := by subst hL; simp only [bc, b12]
  clear hL b5 b11 b12 sw se h6 g6 hc5 hb5 hj5 hk5 ln5 lj5
  depart
  clear k5
  proceed k6
  cases t
  rotate_left
  · go
    rw [refused_args]
    ev [Nat.sub_self, List.drop_zero]
    calleeL raw_refused q C (d + 3) _ s6 w5 r a n2 m2 q2 f2 e2 c hc6 _ _
    rintro v s7 _ w7 h7 q7 ⟨av, p7, cl⟩ _
    go
    returns (.pure _), ⟨⟨Post.next p2 e2 p7, cl.spent t1 (by rw [← f2.store, f1.store])⟩, .inl ⟨rfl, v, rfl, av.of p2.grow.next⟩⟩
  go
  ev [list_three]
  go
  have same : (if m0 = 8 then if m1 = 9 then if m2' = 10 then some true else some false else some false else some false) =
      some (decide ([m0, m1, m2'] = [8, 9, 10])) := by
    by_cases h0 : m0 = 8 <;> by_cases h1 : m1 = 9 <;> by_cases h2 : m2' = 10 <;> simp [h0, h1, h2]
  rw [same]
  clear same
  here s7 hs7
  have k7 : Rest q u5 0 r a n s w s7 w5 := by subst hs7; exact ⟨by go, by calm, by left, since⟩
  have hc7 : s7.cell c = some (.var (some (.obj (.ref a.obj)))) := by subst hs7; go
  have hb7 : s7.cell b = some (.var (some (nat 1024))) := by subst hs7; go
  have hj7 : s7.cell j = some (.list ([m0, m1, m2'].map nat)) := by subst hs7; go
  have hk7 : s7.cell k = some (.list [textV t0, textV t1', textV t2]) := by subst hs7; go
  have ln7 : s6.next < s7.next := by subst hs7; go; omega
  clear hs7 hc6 hb6 hj6 hk6
  depart
  clear k6
  proceed k7
  by_cases e8 : [m0, m1, m2'] = [8, 9, 10]
  rotate_left
  · go
    rw [refused_args]
    ev [Nat.sub_self, List.drop_zero]
    calleeL raw_refused q C (d + 3) _ s7 w5 r a n2 m2 q2 f2 e2 c hc7 _ _
    rintro v s8 _ w8 h8 q8 ⟨av, p8, cl⟩ _
    go
    returns (.pure _), ⟨⟨Post.next p2 e2 p8, cl.spent t1 (by rw [← f2.store, f1.store])⟩, .inl ⟨rfl, v, rfl, av.of p2.grow.next⟩⟩
  injection e8 with e8 e9
  injection e9 with e9 e10
  injection e10 with e10
  subst e8 e9 e10
  go
  obtain ⟨x1, hx1⟩ : ∃ x1, s1.world.store r = some x1 := by obtain ⟨z, -, -, -, z4⟩ := t1; exact ⟨_, z4 v rfl⟩
  have hx7 : s7.world.store r = some x1 := by rw [← f2.store, f1.store]; exact hx1
  rw [← u2]
  have tail := takeOver_tail_run q C d y s7 w5 r a n2 m2 q2 f2 e2 x1 hx7 p hp fits1 shapes
    (fun i hi => by rw [p2.grow.txns]; exact hj i (Nat.le_trans p2.grow.next hi))
    c b j k (by omega) (by omega) (by omega) (by omega) oc (hd j ge) (hd k gk) hc7 hb7 hj7 t0 t1' t2 hk7 small L5 ticket
    b0 b1 b2 b3 b9 b10 b6 b4 b7 b8
  simp only [tr] at tail
  refine Done.weaken tail ?_ ?_
  · rintro o fl L9 s9 w9 ⟨p9, ⟨rfl, ⟨v9, rfl, av⟩, cl⟩ | ⟨rfl, rfl, rc, fr, sub⟩⟩
    · exact ⟨⟨Post.next p2 e2 p9, cl.spent t1 (by rw [← f2.store, f1.store])⟩, .inl ⟨rfl, v9, rfl, av.of p2.grow.next⟩⟩
    · refine ⟨⟨Post.next p2 e2 p9, fun _ h => absurd h (t1.other fun z2 hz2 z hz x hx => ?_)⟩, .inr ⟨rfl, rfl, rc, fr⟩⟩
      rw [hx1] at hz; injection hz with hz; subst hz
      exact sub z2 (by rw [p9.files.store]; exact hz2) x hx
  · intro L9 s9 w9 i9
    exact Fell.next p2 e2 i9

end BCRun
