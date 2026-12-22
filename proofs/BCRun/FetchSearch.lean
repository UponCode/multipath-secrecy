import BCRun.FetchParts

set_option autoImplicit false

/-! `any(not ep.db.execute("SELECT 1 FROM chunks WHERE name=?", (n,)).fetchone() for n in request.names)`: one query for a
name until one is missing, beside one reading of the translation (`Sql.missing`). -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Ref Store Crypto Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def search_sc : Scope :=
  ⟨[dot0, n!"n"], [], [n!"self", n!"request", n!"ep"], Core_fetchLocal_1_around.imports⟩

def gone (x : Store) (n : Nat) : Bool := (Host.Sql.value x.dev.chunks n).isNone

/-- What the search needs from the state `t`, and what it leaves of the state `s` in which it has begun. -/
structure Seek (q : Prop) (r : Ref) (a : Adr) (n c k : Nat) (x : Store) (s t : St) : Prop where
  live : t.mode = .live
  quiet : q → Quiet t.env
  env : supply t.env = supply s.env
  world : t.world = s.world
  store : s.world.store r = some x
  grow : Grow [k] s t
  obj : ∃ h, t.cell a.obj = some (.inst .Store (epFields r h a))
  conn : t.cell a.db = some (.conn (.store r) true n)
  ep : t.cell c = some (.var (some (.obj (.ref a.obj))))

/-- How the loop ends: all names are there; one is missing; a query was refused; the process is lost. -/
inductive Sought (q : Prop) (r : Ref) (a : Adr) (n c k : Nat) (x : Store) (s : St) (ns : List Nat) :
    Except V (Flow Obj) × PyBC.Env Obj × St → Prop
  | all (L : PyBC.Env Obj) (t : St) (h : Seek q r a n c k x s t) (e : ns.any (gone x) = false) :
      Sought q r a n c k x s ns (.ok .go, L, t)
  | one (L : PyBC.Env Obj) (t : St) (h : Seek q r a n c k x s t) (e : ns.any (gone x) = true) :
      Sought q r a n c k x s ns (.error haltV, L, t.setMode .idle)
  | refused (L : PyBC.Env Obj) (v : V) (t : St) (m : t.mode = .live) (nq : ¬q) (u : supply t.env = supply s.env)
      (w : t.world = s.world) (g : Grow [k] s t) (hv : IsExc v) : Sought q r a n c k x s ns (.error v, L, t)
  | lost (L : PyBC.Env Obj) (t : St) (m : t.mode = .dead) (nq : ¬q) (u : supply t.env = supply s.env)
      (w : t.world = undone s.txns s.world) : Sought q r a n c k x s ns (.error haltV, L, t)

/-- One round. -/
theorem seek_round {q : Prop} {C : Crypto} {run : Runner} {r : Ref} {a : Adr} {n c k : Nat} {x : Store} {s : St}
    {n0 : Nat} (i : Nat) (L : PyBC.Env Obj) (t : St) (hi : i < 2147483648) (hL : L n!"ep" = some (.obj (.ref c)))
    (z : Seek q r a n c k x s t) (b1 : a.obj < s.next) (b2 : a.db < s.next) (b3 : c < s.next) (b4 : k < s.next) :
    ∃ z, genRound (prims C run .Core_fetchLocal (searchYield true)) n0 search_sc (.name n!"n") Core_fetchLocal_1_elt (nat i) L t =
        some z ∧ Sought q r a n c k x s [i] z ∧
        ∀ L' t', z = (.ok .go, L', t') → L' n!"ep" = some (.obj (.ref c)) ∧ t'.cell k = t.cell k := by
  obtain ⟨h, hq, hu, hw, hx, hg, ⟨h0, ho⟩, hc, he⟩ := z
  have hx' : t.world.store r = some x := by rw [hw]; exact hx
  have gn := hg.next
  have keep : ∀ (t' : St) (e1 : HEnv) (_ : Unit), (q → Quiet e1) → supply e1 = supply s.env →
      (∀ j, j < t.next → t'.cell j = t.cell j) → t.next ≤ t'.next → t'.world = t.world → t'.txns = t.txns → t'.out = t.out →
      t'.saves = t.saves → t'.mode = .live → t'.env = e1 → Seek q r a n c k x s t' :=
    fun t' e1 _ q1 u1 cells next world txns out saves live env =>
      ⟨live, by rw [env]; exact q1, by rw [env]; exact u1, world.trans hw, hx,
        ⟨Nat.le_trans gn next, fun j hj hk => (cells j (by omega)).trans (hg.cells j hj hk), txns.trans hg.txns, out.trans hg.out,
          by rw [saves]; exact hg.saves⟩,
        ⟨h0, (cells _ (by omega)).trans ho⟩, (cells _ (by omega)).trans hc, (cells _ (by omega)).trans he⟩
  unfold genRound yieldOne
  simp only [bc, h, hL, ho, hc, he, evalIfs, evalGens, Core_fetchLocal_1_elt]
  disk e1 hd
  · have q1 : q → Quiet e1 := fun y => hd.quiet (hq y)
    have u1 : supply e1 = supply s.env := hd.supply.trans hu
    rcases hv : Host.dictGet x.dev.chunks i with _ | b
    · simp only [bc, h, hx', hv]
      refine ⟨_, rfl, .one _ _ (keep ((t.setEnv e1).alloc (.cursor [] (.obj (.neg 0)))) e1 () q1 u1 (fun j hj => ?_) (Nat.le_succ _) rfl rfl rfl rfl h rfl) ?_, fun _ _ e => by cases e⟩
      · simp only [bc, Nat.ne_of_lt hj]
      · simp [gone, Host.Sql.value, hv]
    · simp only [bc, h, hx', hv, searchYield]
      refine ⟨_, rfl, .all _ _ (keep (((t.setEnv e1).alloc (.cursor [.tup [.lit (.int 1)]] (.obj (.neg 0)))).setCell t.next
        (.cursor [] (.obj (.neg 0)))) e1 () q1 u1 (fun j hj => ?_) (Nat.le_succ _) rfl rfl rfl rfl h rfl) ?_, fun _ _ e => ?_⟩
      · simp only [bc, Nat.ne_of_lt hj]
      · simp [gone, Host.Sql.value, hv]
      · cases e
        have := Nat.lt_of_lt_of_le b4 gn
        exact ⟨by simp only [bc, hL], by simp only [bc, Nat.ne_of_lt this]⟩
  · simp only [bc]
    exact ⟨_, rfl, .refused _ _ _ h (fun y => hd.loud (hq y)) (hd.supply.trans hu) hw ⟨gn, hg.cells, hg.txns, hg.out, hg.saves⟩
      (isExc _ _), fun _ _ e => by cases e⟩
  · simp only [bc]
    exact ⟨_, rfl, .lost _ _ rfl (fun y => hd.loud (hq y)) (hd.supply.trans hu) (by
      show undone t.txns t.world = _
      rw [hg.txns, hw]), fun _ _ e => by cases e⟩

theorem seek_loop {q : Prop} {C : Crypto} {run : Runner} {r : Ref} {a : Adr} {n c k : Nat} {x : Store} {s : St}
    {n0 : Nat} (b1 : a.obj < s.next) (b2 : a.db < s.next) (b3 : c < s.next) (b4 : k < s.next) (kd : a.obj ≠ k) (ko : a.db ≠ k)
    (kc : c ≠ k) :
    ∀ (ns : List Nat) (m : Nat) (L : PyBC.Env Obj) (t : St), ns.length < m → (∀ i ∈ ns, i < 2147483648) →
      L n!"ep" = some (.obj (.ref c)) → Seek q r a n c k x s t → t.cell k = some (.iter (ns.map nat)) →
      ∃ z, (prims C run .Core_fetchLocal (searchYield true)).loop none (.obj (.ref k))
        (genRound (prims C run .Core_fetchLocal (searchYield true)) n0 search_sc (.name n!"n") Core_fetchLocal_1_elt) m L t = some z ∧
        Sought q r a n c k x s ns z
  | _, 0, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], m + 1, L, t, _, _, _, z, hk => by
    rw [loop_succ]
    simp only [bc, z.live, hk, List.map_nil]
    exact ⟨_, rfl, .all _ _ z rfl⟩
  | i :: ns, m + 1, L, t, hn, hb, hL, z, hk => by
    have z' : Seek q r a n c k x s (t.setCell k (.iter (ns.map nat))) := by
      obtain ⟨h, hq, hu, hw, hx, hg, ⟨h0, ho⟩, hc, he⟩ := z
      have cell : ∀ j, j ≠ k → (t.setCell k (.iter (ns.map nat))).cell j = t.cell j := fun j hj => by
        rw [cell_setCell, ite_eq_right hj]
      exact ⟨h, hq, hu, hw, hx, ⟨hg.next, fun j hj hk => (cell j (by simpa using hk)).trans (hg.cells j hj hk), hg.txns, hg.out,
        hg.saves⟩, ⟨h0, (cell _ kd).trans ho⟩, (cell _ ko).trans hc, (cell _ kc).trans he⟩
    obtain ⟨o, h1, h2, h3⟩ := seek_round (C := C) (run := run) (n0 := n0) i L _ (hb i List.mem_cons_self) hL z' b1 b2 b3 b4
    rw [loop_succ]
    simp only [bc, z.live, hk, List.map_cons]
    rw [show (Val.lit (Const.int i) : V) = nat i from rfl, h1]
    cases h2 with
    | all L1 t1 z1 e1 =>
      obtain ⟨hL1, hk1⟩ := h3 _ _ rfl
      obtain ⟨o, h4, h5⟩ := seek_loop b1 b2 b3 b4 kd ko kc ns m L1 t1 (by simpa using hn)
        (fun j hj => hb j (List.mem_cons_of_mem _ hj)) hL1 z1 (by rw [hk1, cell_same])
      simp only [bc]
      refine ⟨o, h4, ?_⟩
      simp only [List.any_cons, List.any_nil, Bool.or_false] at e1
      cases h5 with
      | all L t h e => exact .all _ _ h (by simp only [List.any_cons, e1, e, Bool.or_false])
      | one L t h e => exact .one _ _ h (by simp only [List.any_cons, e, Bool.or_true])
      | refused L v t m nq u w g hv => exact .refused _ _ _ m nq u w g hv
      | lost L t m nq u w => exact .lost _ _ m nq u w
    | one L1 t1 z1 e1 =>
      simp only [bc]
      simp only [List.any_cons, List.any_nil, Bool.or_false] at e1
      exact ⟨_, rfl, .one _ _ z1 (by simp only [List.any_cons, e1, Bool.true_or])⟩
    | refused L v t m nq u w g hv => simp only [bc]; exact ⟨_, rfl, .refused _ _ _ m nq u w g hv⟩
    | lost L t m nq u w => simp only [bc]; exact ⟨_, rfl, .lost _ _ m nq u w⟩

/-- The result of a function body. -/
def endOf : Except V (Flow Obj) × PyBC.Env Obj × St → Res St
  | (.ok .go, _, t) => (.ok noneV, t)
  | (.ok (.ret v), _, t) => (.ok v, t)
  | (.error e, _, t) => (.error e, t)

theorem missing_reads (q : Prop) (r : Ref) (w : World) (u : Supply) (ns : List Nat) :
    Reads q (Host.Sql.missing r ns) r w u (fun x => ns.any (gone x)) := by
  unfold Host.Sql.missing
  simp only [tr]
  exact ⟨fun x hx => .bind (.done (a := x) (by simp only [hx, Option.map_some])) (.pure _),
    fun hx => .bind_raised (.fails (by simp only [hx, Option.map_none])), fun nq => .bind_raised (.refused nq),
    fun nq => .bind_died (.lost nq)⟩

/-- **The search and `Sql.missing`.** -/
theorem search_missing (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World) (r : Ref) (a : Adr) (n c k : Nat) (x : Store)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (hx : s.world.store r = some x) (h0 : Host.Handle)
    (ho : s.cell a.obj = some (.inst .Store (epFields r h0 a))) (hc : s.cell a.db = some (.conn (.store r) true n))
    (he : s.cell c = some (.var (some (.obj (.ref a.obj))))) (ns : List Nat) (hk : s.cell k = some (.iter (ns.map nat)))
    (hb : ∀ i ∈ ns, i < 2147483648) (b1 : a.obj < s.next) (b2 : a.db < s.next) (b3 : c < s.next) (b4 : k < s.next)
    (kd : a.obj ≠ k) (ko : a.db ≠ k) (kc : c ≠ k) :
    Ends q s.txns (Host.Sql.missing r ns) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ w' = w ∧ s'.world = s.world ∧ Grow [k] s s')
      (fun s' w' => w' = w ∧ s'.world = s.world ∧ Grow [k] s s')
      (searchGen (call C (d + 1)) true .Core_fetchLocal 1 [.obj (.ref c)] (.obj (.ref k)) s) := by
  have hr := missing_reads q r w (supply s.env) ns
  have hz := hr.ok x (by rw [f.store, hx])
  have start : Seek q r a n c k x s s := ⟨h, hq, rfl, rfl, hx, .refl _ _, ⟨h0, ho⟩, hc, he⟩
  -- the run of the code object
  have run : ∃ z, Sought q r a n c k x s ns z ∧ call C (d + 1) .Core_fetchLocal (some 1) (searchYield true) [.obj (.ref k)] [.obj (.ref c)] s =
      endOf z := by
    refine of_tree (P := fun o => ∃ z, Sought q r a n c k x s ns z ∧ o = endOf z) Core_fetchLocal_1_same C d .Core_fetchLocal (some 1) rfl (searchYield true) [.obj (.ref k)]
      [.obj (.ref c)] s
      search_sc [dot0, n!"ep"] true (ns.length + 1) rfl rfl (by rfl) rfl rfl rfl ?_
    have hL : (bindAll [dot0, n!"ep"] [(.obj (.ref k) : V), .obj (.ref c)]) n!"ep" = some (.obj (.ref c)) := rfl
    obtain ⟨z, h1, h2⟩ := seek_loop (q := q) (C := C) (run := call C d) (n0 := ns.length + 1) b1 b2 b3 b4 kd ko kc ns (ns.length + 1)
      (bindAll [dot0, n!"ep"] [.obj (.ref k), .obj (.ref c)]) s (Nat.lt_succ_self _) hb hL start hk
    refine ⟨_, ?_, z, h2, rfl⟩
    rw [List.cons_append, List.nil_append, show Core_fetchLocal_1_src = .genexp Core_fetchLocal_1_elt
      (.cons (.name n!"n") (.attr (.name n!"request") n!"names") .nil .nil) from rfl, gen_eval _ _ _ _ _ _ _ _ (.obj (.ref k))]
    · rw [h1]
      cases h2 with
      | all L t z e => rfl
      | one L t z e => unfold wrap; simp only [bc]; rfl
      | refused L v t m nq u w g hv => unfold wrap; simp only [bc, m]; rfl
      | lost L t m nq u w =>
        unfold wrap
        have : gate (opM C (call C d) .Core_fetchLocal (searchYield true) .stopIter [haltV]) t = (.error haltV, t) :=
          gate_stopped _ _ (by rw [m]; exact fun x => nomatch x)
        simp only [bc, this]; rfl
    · unfold Ops.loadName; rfl
    · simp only [bc, h, hk]
  obtain ⟨z, hs, hr1⟩ := run
  show Ends q s.txns _ w _ _ _ (match call C (d + 1) .Core_fetchLocal (some 1) (searchYield true) [.obj (.ref k)] [.obj (.ref c)] s with
    | (r, s) => match s.mode with
      | .idle => (.ok (boolV true), s.setMode .live)
      | _ => match r with
        | .ok _ => (.ok (boolV !true), s)
        | .error e => (.error e, s))
  rw [hr1]
  cases hs with
  | all L t z e =>
    dsimp only [endOf]
    rw [z.live]
    exact Ends.ret z.env z.live z.quiet hz ⟨by rw [e]; rfl, rfl, z.world, z.grow⟩
  | one L t z e =>
    show Ends q s.txns _ w _ _ _ (.ok (boolV true), (t.setMode .idle).setMode .live)
    rw [live_again z.live]
    exact Ends.ret z.env z.live z.quiet hz ⟨by rw [e], rfl, z.world, z.grow⟩
  | refused L v t m nq u wo g hv =>
    dsimp only [endOf]
    rw [m]
    exact Ends.exc u m (fun x => absurd x nq) hv (hr.refused nq) ⟨rfl, wo, g⟩
  | lost L t m nq u wo =>
    dsimp only [endOf]
    rw [m]
    exact .inr ⟨m, w, by rw [show supply t.env = _ from u]; exact hr.lost nq, by rw [wo]; exact f.undone⟩

/-- `search_missing` for the iterator that was just made. -/
theorem search_step (q : Prop) (C : Crypto) (d : Nat) (s : St) (w : World) (r : Ref) (a : Adr) (n c : Nat) (x : Store)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n) (hx : s.world.store r = some x)
    (he : s.cell c = some (.var (some (.obj (.ref a.obj))))) (ns : List Nat) (hb : ∀ i ∈ ns, i < 2147483648) (b : c < s.next) :
    Ends q s.txns (Host.Sql.missing r ns) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ w' = w ∧ (∀ j, j < s.next → s'.cell j = s.cell j) ∧ Post r a n s w s' w')
      (fun s' w' => Post r a n s w s' w')
      (searchGen (call C (d + 1)) true .Core_fetchLocal 1 [.obj (.ref c)] (.obj (.ref s.next)) (s.alloc (.iter (ns.map nat)))) := by
  have b1 := e.obj_lt; have b2 := e.db_lt; have b3 := e.pend_lt
  have cell : ∀ j, j < s.next → (s.alloc (.iter (ns.map nat))).cell j = s.cell j := fun j hj => by
    simp only [bc, Nat.ne_of_lt hj]
  have mk : ∀ s' : St, s'.world = s.world → Grow [s.next] (s.alloc (.iter (ns.map nat))) s' →
      (∀ j, j < s.next → s'.cell j = s.cell j) ∧ (True → Post r a n s w s' w) := by
    intro s' hw g
    have gn : s.next + 1 ≤ s'.next := g.next
    have back : ∀ j, j < s.next → s'.cell j = s.cell j := fun j hj =>
      (g.cells j (Nat.lt_succ_of_lt hj) (by simp; omega)).trans (cell j hj)
    refine ⟨back, fun _ => ⟨by rw [hw]; exact f, ⟨by omega, fun j hj _ => back j hj, g.txns, g.out, g.saves⟩, ⟨n, ?_, Nat.le_refl _, fun _ => by rw [hw]⟩,
      fun _ _ => rfl, rfl, Nat.le_refl _⟩⟩
    obtain ⟨kvs, h1, h2⟩ := e.pend
    exact ⟨(back _ b1).trans e.obj, (back _ b2).trans e.conn, ⟨kvs, (back _ b3).trans h1, h2⟩, by omega, by omega, by omega, e.obj_db, e.obj_pend, e.db_pend⟩
  refine (search_missing q C d (s.alloc (.iter (ns.map nat))) w r a n c s.next x h hq f hx _ ((cell _ b1).trans e.obj)
    ((cell _ b2).trans e.conn) ((cell _ b).trans he) ns (cell_new _ _) hb (Nat.lt_succ_of_lt b1) (Nat.lt_succ_of_lt b2)
    (Nat.lt_succ_of_lt b) (Nat.lt_succ_self _) (by omega) (by omega) (by omega)).imp ?_ ?_
  · rintro x v s' w' ⟨hv, rfl, hw, g⟩
    exact ⟨hv, rfl, (mk s' hw g).1, (mk s' hw g).2 trivial⟩
  · rintro s' w' ⟨rfl, hw, g⟩
    exact (mk s' hw g).2 trivial

end BCRun
