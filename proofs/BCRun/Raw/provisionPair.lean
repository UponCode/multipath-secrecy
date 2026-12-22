import BCRun.Raw.provisionPairParts

set_option autoImplicit false

/-! `controller.provision_pair`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Slot Part Fault Policy token)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-! ### The random name of the policy transaction

The translation draws the name `initial` first; Python writes the first four statements before it. A statement that fails
before the name is drawn is a BEGIN that fails. -/

/-- One more statement without an effect at the beginning of a transaction can be left out. -/
theorem Runs.shorter {α : Type} {q : Prop} {p : Part} {m : HM α} {w w' : World} {u u' : Supply} {r : HRes α}
    (h : Runs q (Host.transaction p (Host.access (fun w => some ((), w)) >>= fun _ => m)) w u r w' u') :
    Runs q (Host.transaction p m) w u r w' u' := by
  obtain ⟨ps, cs, h, k⟩ := h
  have self : p.restore w w = w := by cases p <;> simp [Part.restore]
  match ps, h, k with
  | [], h, _ =>
    have := congrArg (fun x : HRes α × HEnv × World => x.2.1.faults) (h [.refuse] [])
    exact absurd this (by show ([] : List Fault) ≠ [.refuse]; simp)
  | [f1], h, k =>
    by_cases e : f1 = .none
    · subst e
      have := congrArg (fun x : HRes α × HEnv × World => x.2.1.faults) (h [.refuse] [])
      exact absurd this (by show ([] : List Fault) ≠ [.refuse]; simp)
    · exact ⟨[f1], cs, fun fs cs' => by rw [← h fs cs']; cases f1 <;> first | exact absurd rfl e | rfl, k⟩
  | f1 :: f2 :: ps, h, k =>
    by_cases e : f1 = .none
    · subst e
      refine ⟨f2 :: ps, cs, fun fs cs' => ?_, fun x => ⟨fun f hf => (k x).1 f (List.mem_cons_of_mem _ hf), (k x).2⟩⟩
      rw [← h fs cs']
      cases f2 with
      | none => rfl
      | refuse | late => exact congrArg (fun v => ((.raised, _, v) : HRes α × HEnv × World)) self.symm
      | die | dieLate => exact congrArg (fun v => ((.died, _, v) : HRes α × HEnv × World)) self.symm
    · exact ⟨f1 :: f2 :: ps, cs, fun fs cs' => by rw [← h fs cs']; cases f1 <;> first | exact absurd rfl e | rfl, k⟩

/-- An evaluation simulates a program if it simulates one that has no other runs. -/
theorem Done.recode {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t t' : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}
    {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (hr : ∀ r w' u', Runs q t w u r w' u' → Runs q t' w u r w' u') (h : Done (EndsL q txns t w u K E) o) :
    Done (EndsL q txns t' w u K E) o := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, h⟩ := h
  · rcases h with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · exact ⟨_, rfl, .inl ⟨m, qu, x, w1, hr _ _ _ r, e⟩⟩
    · exact ⟨_, rfl, .inr ⟨m, w1, hr _ _ _ r, e⟩⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := h
    exact ⟨_, rfl, m, qu, x, w1, hr _ _ _ r, e⟩

/-- `Policy.create` with the four statements that Python writes before it draws the name. -/
def slowCreate (pair client purpose label : Nat) (pins marks : Nat × Nat) : HM Nat :=
  Host.transaction .policy (do
    Host.access fun w => some ((), w)
    Host.access fun w => some ((), w)
    Host.access fun w => some ((), w)
    Host.access fun w => some ((), w)
    Host.access fun w => some ((), w)
    let initial ← token
    Host.access fun w => if w.policy.isNone then
      some ((), {w with policy := some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, marks.1, marks.2, pair, initial⟩}) else none
    pure initial)

theorem slow_create {q : Prop} (pair client purpose label : Nat) (pins marks : Nat × Nat) {w w' : World} {u u' : Supply}
    {r : HRes Nat} (h : Runs q (slowCreate pair client purpose label pins marks) w u r w' u') :
    Runs q (Host.Policy.create pair client purpose label pins marks) w u r w' u' := h.shorter.shorter.shorter.shorter.shorter

/-- The connection to the new policy database is open. -/
def PolicyOpen (i : Nat) (s : St) : Prop := i < s.next ∧ ∃ n, s.cell i = some (.conn .policy true n)

/-- Inside the transaction that began in `s`: only the policy has changed, and its rows are `x`. -/
structure InPolicy (i : Nat) (s : St) (x : Option Policy) (s1 : St) : Prop where
  world : s1.world = {s.world with policy := x}
  live : s1.mode = .live
  conn : PolicyOpen i s1
  txns : s1.txns = [(i, .policy, s.world)]

theorem InPolicy.setEnv {i : Nat} {s s1 : St} {x : Option Policy} (h : InPolicy i s x s1) (e : HEnv) : InPolicy i s x (s1.setEnv e) :=
  ⟨h.world, h.live, h.conn, h.txns⟩

/-- The process is lost: the database is as it was at the beginning. -/
theorem InPolicy.lost {i : Nat} {s s1 : St} {w : World} {x : Option Policy} (h : InPolicy i s x s1) (f : Files s.world w) (e : HEnv) :
    Files (s1.setEnv e).die.world (undone [(i, .policy, s.world)] w) := by
  show Files (undone s1.txns s1.world) _
  rw [h.txns, h.world]
  exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, rfl, f.site⟩

theorem InPolicy.alloc {i : Nat} {s s1 : St} {x : Option Policy} (h : InPolicy i s x s1) (c : Cell) : InPolicy i s x (s1.alloc c) := by
  obtain ⟨lt, n, k⟩ := h.conn
  exact ⟨h.world, h.live, ⟨Nat.lt_succ_of_lt lt, n, by rw [cell_alloc, ite_eq_right (Nat.ne_of_lt lt)]; exact k⟩, h.txns⟩
theorem InPolicy.setCell {i : Nat} {s s1 : St} {x : Option Policy} (h : InPolicy i s x s1) (j : Nat) (c : Cell) (ne : i ≠ j) :
    InPolicy i s x (s1.setCell j c) := by
  obtain ⟨lt, n, k⟩ := h.conn
  exact ⟨h.world, h.live, ⟨lt, n, by rw [cell_setCell, ite_eq_right ne]; exact k⟩, h.txns⟩
theorem InPolicy.next {i : Nat} {s s1 : St} {x : Option Policy} (h : InPolicy i s x s1) (e : HEnv) (x' : Option Policy) (n : Nat) (c : Cell) :
    InPolicy i s x' ((((s1.setEnv e).setWorld {s.world with policy := x'}).setCell i (.conn .policy true n)).alloc c) := by
  have lt := h.conn.1
  exact ⟨rfl, h.live, ⟨Nat.lt_succ_of_lt lt, n, by rw [cell_alloc, ite_eq_right (by exact Nat.ne_of_lt lt)]; exact cell_same _ _ _⟩, h.txns⟩

/-- One statement of the transaction in the state described by `P`: its two failures are closed, and the next state is `s2`
with the rows `x`. -/
macro "pop" e:ident m:ident P:term:max f:ident : tactic => `(tactic| (
  disk $e he
  rotate_left 1
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) $m (isExc _ _) (fun nq => .bind_raised (.refused nq))
      ⟨by assumption, rfl, _, InPolicy.setEnv $P _⟩
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl (fun nq => .bind_died (.lost nq)) (InPolicy.lost $P $f _)
  try simp only [bc] at he
  have hue := he.supply
  have hqe := Fine.still he (by calm)
  clear he))

/-- The transaction that writes the rows of the new policy. -/
theorem pair_policy (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (L : PyBC.Env Obj)
    (client purpose label limit starts sessions pair i : Nat) (pins marks : Nat × Nat)
    (N : PairNames client purpose label limit starts sessions pair L)
    (l1 : L n!"pins" = some (.tup [namedV pins.1, namedV pins.2])) (l2 : L n!"marks" = some (.tup [nat marks.1, nat marks.2]))
    (l3 : L n!"db" = some (.obj (.ref i))) (op : PolicyOpen i s)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (ht : s.txns = []) (np : w.policy = none)
    (lab : label < 18446744073709551616)
    (hm : q → marks.1 < 9223372036854775808 ∧ marks.2 < 9223372036854775808) :
    Done (EndsL q [] (Host.Policy.create pair client purpose label pins marks) w (supply s.env)
      (fun x fl L' s' w' => fl = .go ∧ (PairNames client purpose label limit starts sessions pair L' ∧ L' n!"db" = some (.obj (.ref i)) ∧
        L' n!"marks" = some (.tup [nat marks.1, nat marks.2]) ∧ L' n!"initial" = some (namedV x)) ∧ x ≠ 0 ∧ PolicyOpen i s' ∧
        Files s'.world w' ∧ s'.txns = [] ∧ w'.site = w.site)
      (fun L' s' w' => L' n!"db" = some (.obj (.ref i)) ∧ PolicyOpen i s' ∧ Files s'.world w' ∧ s'.txns = []))
      (evalWith (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (withItems (dropS 2 (tryBody (dropS 10 provisionPair_body))))
        (evalSs (prims C (call C (d + 6)) .provisionPair y) 3 provisionPair_sc (withBody (dropS 2 (tryBody (dropS 10 provisionPair_body)))) none)
        none L s) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N
  obtain ⟨li, n, hi⟩ := op
  refine Done.recode (t := slowCreate pair client purpose label pins marks) (fun _ _ _ => slow_create _ _ _ _ _ _) ?_
  simp only [provisionPair_body, dropS, tryBody, withItems, withBody]
  rw [← ht]
  refine with_txn (n := n) (i := i)
    (KB := fun x fl L' s' w' => fl = .go ∧ (PairNames client purpose label limit starts sessions pair L' ∧ L' n!"db" = some (.obj (.ref i)) ∧
        L' n!"marks" = some (.tup [nat marks.1, nat marks.2]) ∧ L' n!"initial" = some (namedV x)) ∧ x ≠ 0 ∧ ∃ p, w' = {w with policy := some p} ∧
        InPolicy i s (some p) s')
    (EB := fun L' s' w' => L' n!"db" = some (.obj (.ref i)) ∧ w' = w ∧ ∃ x, InPolicy i s x s')
    h hq f hi (by rw [ht]; rfl) (by ev [h, l3]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he qe
    rw [← he]
    have P1 : InPolicy i s none ((s.setEnv e).setTxns ((i, .policy, s.world) :: s.txns)) :=
      ⟨by rw [← np, f.policy]; rfl, h, ⟨li, n, hi⟩, by rw [ht]; rfl⟩
    have q1 : q → Quiet ((s.setEnv e).setTxns ((i, .policy, s.world) :: s.txns)).env := qe
    have u1 : supply e = supply ((s.setEnv e).setTxns ((i, .policy, s.world) :: s.txns)).env := rfl
    rw [u1]
    generalize (s.setEnv e).setTxns ((i, .policy, s.world) :: s.txns) = s1 at P1 q1 u1 ⊢
    clear u1 he qe
    obtain ⟨-, v1, c1⟩ := P1.conn
    have m1 := P1.live
    have w1 := P1.world
    have a1 : i ≠ s1.next := Nat.ne_of_lt P1.conn.1
    ev [a1, m1, lab, l1, l2, l3, n9, n2, n3, n4, c1, w1]
    hold R hR
    pop e1 m1 P1 f
    go

    refine Done.stepL (.done rfl) ?_
    here s2 hs2
    have q2 : q → Quiet s2.env := by rw [← hs2]; assumption
    have u2 : supply s1.env = supply s2.env := by rw [← hs2]; exact Eq.symm (by assumption)
    have P2 : InPolicy i s none s2 := by rw [← hs2]; exact P1.next _ _ _ _
    rw [u2]
    clear hs2 a1 c1 m1 w1 P1 q1 u2
    subst hR
    obtain ⟨-, v2, c2⟩ := P2.conn
    have m2 := P2.live
    have w2 := P2.world
    have a2 : i ≠ s2.next := Nat.ne_of_lt P2.conn.1
    ev [a2, m2, lab, l1, l2, l3, n9, n2, n3, n4, c2, w2]
    hold R hR
    pop e2 m2 ((P2.alloc _).setCell _ _ a2) f
    go

    refine Done.stepL (.done rfl) ?_
    here s3 hs3
    have q3 : q → Quiet s3.env := by rw [← hs3]; assumption
    have u3 : supply s2.env = supply s3.env := by rw [← hs3]; exact Eq.symm (by assumption)
    have P3 : InPolicy i s (some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, 0, 0, 0, 0⟩) s3 := by rw [← hs3]; exact ((P2.alloc _).setCell _ _ a2).next _ _ _ _
    rw [u3]
    clear hs3 a2 c2 m2 w2 P2 q2 u3
    subst hR
    obtain ⟨-, v3, c3⟩ := P3.conn
    have m3 := P3.live
    have w3 := P3.world
    have a3 : i ≠ s3.next := Nat.ne_of_lt P3.conn.1
    ev [a3, m3, lab, l1, l2, l3, n9, n2, n3, n4, c3, w3]
    hold R hR
    pop e3 m3 P3 f
    go

    refine Done.stepL (.done rfl) ?_
    here s4 hs4
    have q4 : q → Quiet s4.env := by rw [← hs4]; assumption
    have u4 : supply s3.env = supply s4.env := by rw [← hs4]; exact Eq.symm (by assumption)
    have P4 : InPolicy i s (some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, 0, 0, 0, 0⟩) s4 := by rw [← hs4]; exact P3.next _ _ _ _
    rw [u4]
    clear hs4 a3 c3 m3 w3 P3 q3 u4
    subst hR
    obtain ⟨-, v4, c4⟩ := P4.conn
    have m4 := P4.live
    have w4 := P4.world
    have a4 : i ≠ s4.next := Nat.ne_of_lt P4.conn.1
    ev [a4, m4, lab, l1, l2, l3, n9, n2, n3, n4, c4, w4]
    hold R hR
    pop e4 m4 P4 f
    go
    by_cases k1 : marks.1 < 9223372036854775808
    rotate_left
    · go
      raises (.bind_raised (.refused fun x => k1 (hm x).1)), ⟨l3, rfl, _, P4.setEnv _⟩
    by_cases k2 : marks.2 < 9223372036854775808
    rotate_left
    · go
      raises (.bind_raised (.refused fun x => k2 (hm x).2)), ⟨l3, rfl, _, P4.setEnv _⟩
    go

    refine Done.stepL (.done rfl) ?_
    here s5 hs5
    have q5 : q → Quiet s5.env := by rw [← hs5]; assumption
    have u5 : supply s4.env = supply s5.env := by rw [← hs5]; exact Eq.symm (by assumption)
    have P5 : InPolicy i s (some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, marks.1, marks.2, 0, 0⟩) s5 := by rw [← hs5]; exact P4.next _ _ _ _
    rw [u5]
    clear hs5 a4 c4 m4 w4 P4 q4 u5
    subst hR
    obtain ⟨-, v5, c5⟩ := P5.conn
    have m5 := P5.live
    have w5 := P5.world
    have a5 : i ≠ s5.next := Nat.ne_of_lt P5.conn.1
    ev [a5, m5, lab, l1, l2, l3, n9, n2, n3, n4, c5, w5]
    hold R hR
    pop e5 m5 P5 f
    go

    refine Done.stepL (.done rfl) ?_
    here s6 hs6
    have q6 : q → Quiet s6.env := by rw [← hs6]; assumption
    have u6 : supply s5.env = supply s6.env := by rw [← hs6]; exact Eq.symm (by assumption)
    have P6 : InPolicy i s (some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, marks.1, marks.2, 0, 0⟩) s6 := by rw [← hs6]; exact P5.next _ _ _ _
    rw [u6]
    clear hs6 a5 c5 m5 w5 P5 q5 u6
    subst hR
    have m6 := P6.live
    obtain ⟨-, v6, c6⟩ := P6.conn
    have w6 := P6.world
    have a6 : i ≠ s6.next := Nat.ne_of_lt P6.conn.1
    beta_target
    ev [m6, n9, l3, c6, w6, a6]
    rcases tk : s6.env.tokens with _ | ⟨t, ts⟩
    · go
      raises (.bind_raised (.no_token_of tk)), ⟨l3, rfl, _, P6⟩
    refine Done.stepL (.token_of tk) ?_
    go
    here s7 hs7
    have P7 : InPolicy i s (some ⟨pair, client, purpose, 0, 0, false, label, pins.1, pins.2, marks.1, marks.2, 0, 0⟩) s7 := by
      rw [← hs7]; exact P6.setEnv _
    have q7 : q → Quiet s7.env := by rw [← hs7]; exact q6
    have u7 : supply {s6.env with tokens := ts} = supply s7.env := by rw [← hs7]; rfl
    rw [u7]
    have c7' : s7.cell i = some (.conn .policy true v6) := by rw [← hs7]; exact c6
    clear hs7 u7 q6 P6 tk
    have w7 := P7.world
    have m7 := P7.live
    have c7 : s7.cell i = some (.conn .policy true v6) := c7'
    have l3 : (L.set n!"initial" (some (.obj (.named false (t + 1))) : Option V)) n!"db" = some (.obj (.ref i)) := by
      simp only [env_set]; exact l3
    pop e7 m7 P7 f
    refine Done.stepL (.done (by rw [np]; rfl)) ?_
    go
    returns (.pure _), ⟨rfl, ⟨?_, l3, by simp only [env_set]; exact l2, by simp only [env_set]; rfl⟩, Nat.succ_ne_zero _,
      _, rfl, P7.next _ _ _ _⟩
    constructor <;> (simp only [env_set]; assumption)
  · rintro x fl L' s2 w2 ⟨-, -, -, p, rfl, P⟩
    exact ⟨by rw [P.world]; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, rfl, f.site⟩, by rw [P.txns, ht]⟩
  · rintro L' s2 w2 ⟨-, -, x, P⟩
    rw [P.txns, ht]
  · rintro x fl L' s2 w2 e ⟨rfl, nm, ne, p, rfl, P⟩
    exact ⟨rfl, nm, ne, P.conn, by rw [P.world]; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, rfl, f.site⟩, rfl, rfl⟩
  · intro e
    exact ⟨l3, ⟨li, n, hi⟩, f, rfl⟩
  · rintro x fl L' s2 w2 e ⟨-, nm, -, p, rfl, P⟩
    exact ⟨nm.2.1, P.conn, by rw [P.world]; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, rfl, f.site⟩, rfl⟩
  · rintro x fl L' s2 w2 e ⟨-, nm, -, p, rfl, P⟩
    exact ⟨nm.2.1, P.conn, by rw [P.world]; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, rfl⟩
  · rintro L' s2 w2 ⟨ld, rfl, x, P⟩
    exact ⟨ld, P.conn, by rw [P.world]; exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, rfl⟩
theorem PolicyOpen.grow {i : Nat} {s s' : St} (o : PolicyOpen i s) (g : Grow [] s s') : PolicyOpen i s' := by
  obtain ⟨a, n, b⟩ := o
  exact ⟨Nat.lt_of_lt_of_le a g.next, n, by rw [g.cells i a (fun h => nomatch h)]; exact b⟩

/-- `try .. finally`, where the last part only works on memory. -/
theorem try_finally {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K K' : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E E' : PyBC.Env Obj → St → World → Prop} {cur : Option V}
    {fin : Option V → PyBC.Env Obj → St → RS (Flow Obj)} {o : Option (Except V (Flow Obj) × PyBC.Env Obj × St)}
    (hb : Done (EndsL q txns t w u K E) o)
    (hk : ∀ x fl L s w1, s.mode = .live → K x fl L s w1 → fl = .go ∧
      ∃ L' s', fin cur L s = some (.ok .go, L', s') ∧ s'.mode = .live ∧ s'.env = s.env ∧ K' x .go L' s' w1)
    (he : ∀ v L s w1, s.mode = .live → E L s w1 →
      ∃ L' s', fin (some v) L s = some (.ok .go, L', s') ∧ s'.mode = .live ∧ s'.env = s.env ∧ E' L' s' w1)
    (hgone : ∀ c L s, s.mode = .dead → ∃ v' L', fin c L s = some (.error v', L', s)) :
    Done (EndsL q txns t w u K' E') (finS cur fin o) := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, hb⟩ := hb
  · rcases hb with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · have m : s.mode = .live := m
      obtain ⟨L', s', h1, h2, h3, h4⟩ := he v L s w1 m e
      refine ⟨(.error v, L', s'), ?_, .inl ⟨h2, ?_, x, w1, ?_, h4⟩⟩
      · simp only [finS, h1, goS, thenS]
      · show q → Quiet s'.env; rw [h3]; exact qu
      · show Runs q t w u .raised w1 (supply s'.env); rw [h3]; exact r
    · obtain ⟨v', L', h1⟩ := hgone (some v) L s m
      exact ⟨(.error v', L', s), by simp only [finS, h1, goS, thenS], .inr ⟨m, w1, r, e⟩⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hb
    have m : s.mode = .live := m
    obtain ⟨rfl, L', s', h1, h2, h3, h4⟩ := hk x fl L s w1 m e
    refine ⟨(.ok .go, L', s'), ?_, h2, ?_, x, w1, ?_, h4⟩
    · simp only [finS, h1, goS]
    · show q → Quiet s'.env; rw [h3]; exact qu
    · show Runs q t w u (.ok x) w1 (supply s'.env); rw [h3]; exact r

/-- **`provision_pair`.** `h_open`: the constructor of an endpoint on a store that `create` has just made. The conditions on `w`
hold in the empty directory in which a pair is made; those under `q` are the tests of the function. -/
theorem raw_provisionPair (q : Prop) (C : Crypto) (d k : Nat) (y : Yield) (s : St) (w : World)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (ht : s.txns = [])
    (np : w.policy = none) (na : ∀ r, w.anchor r = none) (so : SiteOk w)
    (client purpose label limit starts sessions : Nat)
    (B : q → Bootable client purpose label limit starts sessions) (hk : q → k + 1 < 9223372036854775808)
    (h_open : ∀ r w1, Untouched label limit starts sessions r w1 → OpensStore q C (d + 1) k r 0 w1) :
    Ends q [] (Host.provisionPair client purpose label limit starts sessions) w (supply s.env)
      (fun x v s' w' => v = siteV x ∧ Files s'.world w' ∧ s'.txns = []) (fun s' w' => Files s'.world w' ∧ s'.txns = [])
      (call C (d + 7) .provisionPair none y [rootV, namedV client, namedV purpose, labelV label, nat limit, nat starts, nat sessions,
        registryV] [] s) := by
  refine of_tree provisionPair_same C (d + 6) .provisionPair none rfl y _ _ s provisionPair_sc
    [n!"root", n!"client", n!"purpose", n!"label", n!"limit", n!"starts", n!"sessions", n!"registry"] false 3 rfl rfl (by rfl) rfl rfl rfl ?_
  unfold provisionPair_src Src.eval
  dsimp only
  generalize hL : bindAll _ _ = L
  have l1 : L n!"root" = some (.obj (.path .root)) := by subst hL; rfl
  have l2 : L n!"client" = some (namedV client) := by subst hL; rfl
  have l3 : L n!"purpose" = some (namedV purpose) := by subst hL; rfl
  have l4 : L n!"label" = some (labelV label) := by subst hL; rfl
  have l5 : L n!"limit" = some (nat limit) := by subst hL; rfl
  have l6 : L n!"starts" = some (nat starts) := by subst hL; rfl
  have l7 : L n!"sessions" = some (nat sessions) := by subst hL; rfl
  have l8 : L n!"registry" = some (.obj (.path .site)) := by subst hL; rfl
  clear hL
  rw [evalSs_split _ _ _ _ 6]
  generalize hR : dropS 6 provisionPair_body = R
  simp only [provisionPair_body, takeS]
  ev [h, l2, l3, provisionPair_0_gens]
  simp only [Host.provisionPair, tr]
  search pairNames_gen C s.next _ client purpose, blankStr
  by_cases h8 : [namedV client, namedV purpose].any blankStr = true
  · rw [h8]
    ev [h]
    raises (.bind_raised (.refused fun x => ?_)), ⟨f, ht⟩
    have := B x
    simp only [List.any_cons, List.any_nil, blankStr, namedV, this.client, this.purpose, decide_false, Bool.or_self] at h8
    exact nomatch h8
  rw [Bool.eq_false_iff.mpr h8]
  ev [h, l1, l8]
  refine Done.step (.done rfl) ?_
  durable e1 he rfl
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _) (fun nq => .bind_raised (.refused nq)) ⟨f, ht⟩
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _) (fun nq => .bind_raised (.refused nq)) ⟨f, ht⟩
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl (fun nq => .bind_died (.lost nq)) (Files.undoneAt f ht)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl (fun nq => .bind_died (.lost nq)) (Files.undoneAt f ht)
  try simp only [bc] at he
  have hue := he.supply
  have hqe := Fine.still he (by calm)
  clear he
  refine Done.step (.done rfl) ?_
  have eu : s.env.coins = e1.coins ∧ s.env.tokens = e1.tokens := by
    simp only [supply, Prod.mk.injEq] at hue; exact ⟨hue.1.symm, hue.2.symm⟩
  rcases tk : e1.tokens with _ | ⟨t, ts⟩
  · go
    exact .exc (by left) h (by calm) (isExc _ _) (.bind_raised (.no_token_of (eu.2.trans tk))) ⟨f, ht⟩
  refine .step (.token_of (eu.2.trans tk)) ?_
  refine Done.step (.done rfl) ?_
  go
  here s2 hs2
  have h2 : s2.mode = .live := by rw [← hs2]; exact h
  have q2 : q → Quiet s2.env := by rw [← hs2]; exact hqe
  have f2 : Files s2.world w := by rw [← hs2]; exact f
  have t2 : s2.txns = [] := by rw [← hs2]; exact ht
  have u2 : supply ⟨s.env.faults, e1.coins, ts, s.env.choices⟩ = supply s2.env := by rw [← hs2]; rfl
  clear hs2 h8 hqe hue eu tk h hq f ht
  rw [u2, ← t2]
  mcall raw_reserve q C (d + 5) noYield s2 w h2 q2 f2 (by rw [t2]; exact fun _ h => nomatch h) (t + 1) label sessions (fun x => (B x).range) =>
    fun e => ⟨e.files, e.grow.txns⟩
  rintro _ s3 _ w3 h3 q3 ⟨rfl, p3⟩
  rw [t2]
  have t3 : s3.txns = [] := p3.grow.txns.trans t2
  have f3 := p3.files
  have ok3 := p3.ok so
  have pol : w3.policy = none := by rw [p3.only]; exact np
  have an3 : ∀ r, w3.anchor r = none := by rw [p3.only]; exact na
  clear p3
  ev [h3]
  generalize hL : PyBC.Env.set _ n!"registry" _ = L3
  have N : PairNames client purpose label limit starts sessions (t + 1) L3 := by
    subst hL
    constructor <;> (simp only [env_set]; first | assumption | rfl)
  clear hL l1 l2 l3 l4 l5 l6 l7 l8
  subst hR
  rw [evalSs_split _ _ _ _ 2]
  refine Done.congr (hm_bind_assoc _ _ _).symm ?_
  stmt (pair_stores q C d y s3 w3 L3 client purpose label limit starts sessions (t + 1) N h3 q3 f3 t3 an3 B)
  rintro _ _ L4 s4 w4 h4 q4 ⟨rfl, N4, f4, t4, S⟩
  have so4 : SiteOk w4 := by intro z hz; rw [S.site] at hz; exact ok3 z hz
  have po4 : w4.policy = none := S.policy.trans pol
  clear N h3 q3 f3 t3 an3 ok3 pol
  have X := pair_with q C d k y s4 w4 L4 client purpose label limit starts sessions (t + 1) N4 h4 q4 f4 t4 B hk S.fresh h_open
  have step8 : dropS 2 (dropS 6 provisionPair_body) = dropS 8 provisionPair_body := rfl
  rw [step8]
  clear step8
  simp only [provisionPair_body, dropS, withItems, withBody] at X ⊢
  rw [evalSs]
  ev [h4]
  piece X
  clear X
  rintro ⟨pins, marks⟩ _ L5 s5 w5 h5 q5 ⟨rfl, ⟨N5, k1, k2⟩, hm, f5, t5, po5, si5⟩
  dsimp only at k1 k2 hm
  rw [po4] at po5
  have so5 : SiteOk w5 := by intro z hz; rw [si5] at hz; exact so4 z hz
  have lab := S.numbers.word
  clear so4 po4 f4 t4 h4 q4 N4 S
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N5
  ev [h5, n1]
  hold R hR
  dop e5 with exact ⟨f5, t5⟩
  refine Done.step (.done rfl) ?_
  here s6 hs6
  have h6 : s6.mode = .live := by rw [← hs6]; exact h5
  have q6 : q → Quiet s6.env := by rw [← hs6]; assumption
  have u6 : supply s5.env = supply s6.env := by rw [← hs6]; exact Eq.symm (by assumption)
  have f6 : Files s6.world w5 := by rw [← hs6]; exact f5
  have t6 : s6.txns = [] := by rw [← hs6]; exact t5
  have c6 : s6.cell s5.next = some (.conn .policy true 0) := by rw [← hs6]; simp only [bc]
  have x6 : s5.next < s6.next := by rw [← hs6]; exact Nat.lt_succ_self _
  rw [u6]
  clear hs6 u6 h5 q5 f5 t5 si5
  generalize s5.next = i at c6 x6 ⊢
  subst hR
  ev [h6, c6]
  have pr1 : ∀ a, runSql .policy n!"PRAGMA synchronous=FULL" [] a = .rows [] := fun _ => rfl
  have pr2 : ∀ a, runSql .policy n!"PRAGMA secure_delete=ON" [] a = .rows [] := fun _ => rfl
  dop e6 with exact ⟨f6, t6⟩
  dop e7 with exact ⟨f6, t6⟩
  refine Done.step (.done rfl) ?_
  here s7 hs7
  have h7 : s7.mode = .live := by rw [← hs7]; exact h6
  have q7 : q → Quiet s7.env := by rw [← hs7]; assumption
  have u7 : supply s6.env = supply s7.env := by rw [← hs7]; exact Eq.symm ((by assumption : supply e7 = supply e6).trans (by assumption))
  have f7 : Files s7.world w5 := by rw [← hs7]; exact f6
  have t7 : s7.txns = [] := by rw [← hs7]; exact t6
  have o7 : PolicyOpen i s7 := by
    rw [← hs7]
    have a : i ≠ s6.next := Nat.ne_of_lt x6
    have b : i ≠ s6.next + 1 := by omega
    exact ⟨by simp only [bc]; omega, 0, by simp only [bc, a, b]; exact c6⟩
  rw [u7]
  clear hs7 u7 h6 q6 f6 t6 c6 x6
  refine Done.congr (hm_bind_assoc _ _ _).symm ?_
  stmt (try_finally
    (K := fun _ fl L' s' w' => fl = .go ∧ (L' n!"db" = some (.obj (.ref i)) ∧ L' n!"pair" = some (siteV (t + 1))) ∧ PolicyOpen i s' ∧
      Files s'.world w' ∧ s'.txns = [])
    (E := fun L' s' w' => L' n!"db" = some (.obj (.ref i)) ∧ PolicyOpen i s' ∧ Files s'.world w' ∧ s'.txns = [])
    (K' := fun _ fl L' s' w' => fl = .go ∧ L' n!"pair" = some (siteV (t + 1)) ∧ Files s'.world w' ∧ s'.txns = [])
    (E' := fun L' s' w' => Files s'.world w' ∧ s'.txns = []) ?_ ?_ ?_ ?_)
  · lpiece (pair_policy q C d y s7 w5 _ client purpose label limit starts sessions (t + 1) i pins marks
      (by constructor <;> (simp only [env_set]; assumption)) (by simp only [env_set]; exact k1) (by simp only [env_set]; exact k2)
      (by simp only [env_set]; rfl) o7 h7 q7 f7 t7 po5 lab hm)
    rintro initial _ L8 s8 w8 h8 q8 ⟨rfl, ⟨N8, a1, a2, a3⟩, ne, o8, f8, t8, si8⟩
    have so8 : SiteOk w8 := by intro z hz; rw [si8] at hz; exact so5 z hz
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := N8
    have wit := raw_witness q C (d + 4) noYield s8 w8 h8 q8 f8 (by rw [t8]; exact fun _ h => nomatch h) (t + 1) 0 0 marks.1 marks.2 0
      initial true false false [t + 1] [siteV (t + 1)] (fun x => by simp only [siteV, bc, List.contains_cons, List.contains_nil, Bool.or_false]; rfl) [] none
      (fun x _ => ⟨⟨by omega, by omega, (hm x).1, (hm x).2⟩, by simp⟩) (fun _ => so8)
    simp only [ownerV_ne ne, optLabel, List.map_nil] at wit
    rw [t8] at wit
    ev [h8, a1, a2, a3, n8, n9]
    lcall wit => fun e => ⟨a1, o8.grow e.grow, e.files, e.grow.txns.trans t8⟩
    rintro _ s9 x9 w9 h9 q9 ⟨rfl, p9⟩
    go
    returns (.pure _), ⟨rfl, ⟨a1, n9⟩, o8.grow p9.grow, p9.files, p9.grow.txns.trans t8⟩
  · rintro _ _ L8 s8 w8 m8 ⟨rfl, ⟨a1, a2⟩, ⟨a3, n8, a4⟩, a5, a6⟩
    refine ⟨rfl, ?_⟩
    ev [m8, a1, a4, a6]
    exact ⟨_, _, rfl, m8, rfl, a2, a5, a6⟩
  · rintro v L8 s8 w8 m8 ⟨a1, ⟨a3, n8, a4⟩, a5, a6⟩
    ev [m8, a1, a4, a6]
    exact ⟨_, _, rfl, m8, rfl, a5, a6⟩
  · intro v L8 s8 m8
    rcases L8 n!"db" with _ | u
    · simp only [readLocal, raised, bc, m8]
      exact ⟨_, _, rfl⟩
    · go
      exact ⟨_, _, rfl⟩
  · rintro _ _ L8 s8 w8 m8 q8 ⟨rfl, a1, a2, a3⟩
    ev [m8, a1]
    exact ⟨m8, q8, _, _, .pure _, rfl, a2, a3⟩
end BCRun
