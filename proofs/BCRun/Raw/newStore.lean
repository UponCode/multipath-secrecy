import BCRun.Raw.provision

set_option autoImplicit false

/-! `Endpoint._new_store`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def newStore_sc : Scope :=
  ⟨[n!"self", n!"new_store", n!"new_anchor", n!"seed", n!"label", n!"opening", n!"limits"], [], [], Endpoint_newStore_around.imports⟩

/-- Files under staging names do not belong to an endpoint. -/
theorem Beside.post {r p : Ref} {a : Adr} {n : Nat} {s s' : St} {w w' : World} (h : Beside (.staged p) s w s' w')
    (f : Files s.world w) (e : Ep s w r a n) : Post r a n s w s' w' := by
  have hd : w'.handle = w.handle := by have := congrArg World.handle h.rest; exact this
  have hs : w'.store = w.store := by have := congrArg World.store h.rest; exact this
  have cell : ∀ i, i < s.next → s'.cell i = s.cell i := fun i hi => h.grow.cells i hi (by simp)
  obtain ⟨kvs, hk, hp⟩ := e.pend
  refine ⟨h.files, ⟨h.grow.next, fun i hi _ => cell i hi, h.grow.txns, h.grow.out, h.grow.saves⟩, ⟨n, ⟨?_, ?_, ⟨kvs, ?_, ?_⟩,
    Nat.lt_of_lt_of_le e.obj_lt h.grow.next, Nat.lt_of_lt_of_le e.db_lt h.grow.next, Nat.lt_of_lt_of_le e.pend_lt h.grow.next,
    e.obj_db, e.obj_pend, e.db_pend⟩, Nat.le_refl _, fun _ => ?_⟩, fun r' _ => by rw [hd],
    by have := congrArg World.ctl h.rest; exact this, by rw [hd]; exact Nat.le_refl _⟩
  · rw [cell _ e.obj_lt, hd]; exact e.obj
  · rw [cell _ e.db_lt]; exact e.conn
  · rw [cell _ e.pend_lt]; exact hk
  · rw [hd]; exact hp
  · rw [← h.files.store, hs, f.store]

/-- `self._new_store(new_store, new_anchor, seed, label, opening)`. The conditions under `q` are those of
`provision`. After a value the two staged files hold exactly the new store and its mark. -/
theorem raw_newStore (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
    (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n) (p : Ref) (seed : Bytes) (label : Nat)
    (o : Option Host.Opening)
    (al : q → ∀ x, w.store r = some x → Allotted label ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap ∧
      x.dev.checkCap < 9223372036854775808 ∧ x.dev.answerCap < 9223372036854775808)
    (free : q → w.stagedAnchor p = none) (ho : ∀ x, o = some x → x.old < 18446744073709551616 ∧ x.left = 8)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none) :
    Ends q s.txns (Host.Endpoint.newStore r p seed label o) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w' ∧ Beside (.staged p) s w s' w' ∧ ∃ x i, w.store r = some x ∧ 0 < i ∧
        Allotted label ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap ∧
        w' = (Slot.staged p).marked ((Slot.staged p).fill w (Host.madeStore (w.handle r).role seed label x.dev.checkCap x.dev.answerCap o
          ((w.handle r).depth + 1) (w.handle r).startCap (w.handle r).sessionCap i)) (i, 0))
      (fun s' w' => Post r a n s w s' w')
      (call C (d + 3) .Endpoint_newStore none y [.obj (.ref a.obj), .obj (.path (.store p false)), .obj (.path (.anchor p false)),
        bytesV seed, labelV label, openingV o] [] s) := by
  refine of_tree Endpoint_newStore_same C (d + 2) .Endpoint_newStore none rfl y _ _ s newStore_sc
    [n!"self", n!"new_store", n!"new_anchor", n!"seed", n!"label", n!"opening"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_newStore_src, Src.eval, Endpoint_newStore_body, h, eo, ec]
  simp only [Host.Endpoint.newStore, tr]
  op e2
  have q2 : q → Quiet e2 := ‹_›
  have u2 : supply e2 = supply s.env := ‹_›
  rw [← u2]
  cases hx : w.store r with
  | none =>
    have hx1 := fs ▸ hx
    ev [h, hx1]
    refine .raises h q2 (isExc _ _) (.bind_raised (.fails ?_)) ((PostM.refl f e0).setEnv e2)
    show Option.map _ (w.store r) = none
    rw [hx]; rfl
  | some x =>
    have hx1 := fs ▸ hx
    ev [h, hx1, eo]
    refine Done.step (.done (a := x) (w1 := w) (by rw [hx]; rfl)) ?_
    refine Done.step .attr ?_
    refine Done.step .attr ?_
    refine Done.step .attr ?_
    refine Done.step .attr ?_
    generalize hs3 : ((s.setEnv e2).alloc _).setCell s.next _ = s3
    have m3 : s3.mode = .live := by subst hs3; exact h
    have v3 : s3.env = e2 := by subst hs3; rfl
    have t3 : s3.txns = s.txns := by subst hs3; rfl
    have w3 : s3.world = s.world := by subst hs3; rfl
    have b3 : Beside (.staged p) s w s3 w := by
      subst hs3
      refine ⟨f, ⟨Nat.le_succ _, fun i hi _ => ?_, rfl, rfl, List.suffix_rfl⟩, rfl⟩
      have ne : i ≠ s.next := Nat.ne_of_lt hi
      simp only [cell_setCell, cell_alloc, ne, show (s.setEnv e2).next = s.next from rfl, ite_false]; rfl
    have a3 := al
    rw [hx] at a3
    have run := raw_provision q C d noYield s3 w (.staged p) (w.handle r).role seed label x.dev.checkCap x.dev.answerCap o ((w.handle r).depth + 1)
      (w.handle r).startCap (w.handle r).sessionCap m3 (by rw [v3]; exact q2) b3.files (fun y => a3 y x rfl)
      (fun y => by rw [w3]; exact (congrFun (f.stagedAnchor) p).symm.trans (free y)) ho
      (fun j hj => by rw [t3]; exact ht j (Nat.le_trans b3.grow.next hj))
    rw [t3, v3] at run
    partL run
    · rintro _ s4 _ w4 m4 q4 ⟨rfl, b4, hs, al1, i, hi, e4⟩
      ev []
      refine .returns m4 q4 (.pure _) ⟨rfl, (b3.trans b4).post f e0, b3.trans b4, x, i, rfl, hi, al1, e4⟩
    · exact fun b4 => (b3.trans b4).post f e0
end BCRun
