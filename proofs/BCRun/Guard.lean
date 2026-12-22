import BCRun.Raw.authorize
import BCRun.Raw.publish
import BCRun.Dict
import BCRun.Duo

set_option autoImplicit false

/-!
`@_guard`: the captured code of the inner function `guarded` runs (`guarded_run`), and so a command publishes the serial of its
request after it has returned (`guard_call`).
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Loose Request serialOf)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `guarded` before the call of `operation`: the list of the positional arguments and the merged dictionary are on the heap. -/
def gathered (vs : List V) (kvs : List (V × V)) (s : St) : St :=
  (((s.alloc (.list (vs.take 2))).setCell s.next (.list vs)).alloc (.dict [])).setCell (s.next + 1) (.dict kvs)

/-- `guarded` after `operation` has returned `v`: `self._publish(req.serial)`, then `v`. -/
def publishing (C : Crypto) (run : Runner) (self req v : V) (s : St) : Res St :=
  match gate (methodV n!"_publish" self) s with
  | (.error e, s) => (.error e, s)
  | (.ok (g, w), s) =>
    match gate (attrV n!"serial" req) s with
    | (.error e, s) => (.error e, s)
    | (.ok n, s) =>
      match gate (opM C run .guarded noYield .call (g :: (w.toList ++ [n]))) s with
      | (.error e, s) => (.error e, s)
      | (.ok _, s) => (.ok v, s)

/-- One instruction of a code object without an exception table, already decoded. -/
theorem step_plain (O : Ops Obj St) (c : Code) (pc nxt : Nat) (ms : List Mic) (h : c.decode pc = some ⟨pc, ms, 0, nxt⟩) (t : c.table = [])
    (d : Data Obj St) : c.step O (.run pc d) = (execs O c.slotName ms d).cfg nxt id 0 none := by
  simp only [Code.step, h, t, findHandler]

/-- **The run of the captured code of `guarded`**, for any function under the decorator and any arguments: `operation` gets the
arguments of the call; if it returns, `self._publish(req.serial)` runs and the value of `operation` is returned; an exception of
either leaves `guarded`. -/
theorem guarded_run (C : Crypto) (d : Nat) (f : Fn) (self req : V) (rest : List V) (kvs : List (V × V))
    (more : List (Name × V)) (s : St) (k : Nat) (h : s.mode = .live) (hk : s.cell k = some (.dict kvs)) (lk : k < s.next)
    (hm : (kvs.mapM fun e => match e.1 with | .lit (.str x) => some (x, e.2) | _ => none) = some more) :
    call C (d + 1) .guarded none noYield [self, req, .tup rest, .obj (.ref k)] [.obj (.fixed (.obj (.raw f)))] s =
      match callRaw (call C d) f (self :: req :: rest) more (gathered (self :: req :: rest) kvs s) with
      | (.ok v, s) => publishing C (call C d) self req v s
      | r => r := by
  have key : ∀ (o : Outcome Obj) (t : St), guarded_code.run (prims C (call C d) .guarded noYield)
      [self, req, .tup rest, .obj (.ref k)] [.obj (.fixed (.obj (.raw f)))] s 22 = .done o t →
      call C (d + 1) .guarded none noYield [self, req, .tup rest, .obj (.ref k)] [.obj (.fixed (.obj (.raw f)))] s = give o t :=
    fun o t e => call_done C d .guarded none noYield _ _ s guarded_code rfl e
  let u1 := s.alloc (.list [self, req])
  let u2 := u1.setCell s.next (.list (self :: req :: rest))
  let u3 := u2.alloc (.dict [])
  let u4 := u3.setCell (s.next + 1) (.dict kvs)
  let l : V := .obj (.ref s.next)
  let m : V := .obj (.ref (s.next + 1))
  have h1 : u1.mode = .live := h
  have h2 : u2.mode = .live := h
  have h3 : u3.mode = .live := h
  have h4 : u4.mode = .live := h
  have ne : k ≠ s.next := Nat.ne_of_lt lk
  have ne' : k ≠ s.next + 1 := by omega
  generalize hO : prims C (call C d) .guarded noYield = O at key
  have p1 : O.opc .list [self, req] none s = (.ok l, u1) := by
    rw [← hO, opc_list, gate_live h]; rfl
  have p2 : O.opc .listExtend [l, .tup rest] none u1 = (.ok noneV, u2) := by
    rw [← hO, opc_listExtend, gate_live h1]
    simp only [opM, onList, l, u1, cell_new]; rfl
  have p3 : O.opc .listToTuple [l] none u2 = (.ok (.tup (self :: req :: rest)), u2) := by
    rw [← hO, opc_listToTuple, gate_live h2]
    have : u2.cell s.next = some (.list (self :: req :: rest)) := by simp only [u2, cell_same]
    simp only [opM, onList, l, this]
  have p4 : O.opc .dict [] none u2 = (.ok m, u3) := by
    rw [← hO, opc_dict, gate_live h2]; rfl
  have p5 : O.opc .dictMerge [m, .obj (.ref k)] none u3 = (.ok noneV, u4) := by
    rw [← hO, opc_other _ _ _ _ _ _ _ _ (by simp), gate_live h3]
    have e1 : u3.cell (s.next + 1) = some (.dict []) := by simp only [u3, u2, u1, bc, next_alloc]
    have e2 : u3.cell k = some (.dict kvs) := by simp only [u3, u2, u1, bc, ne, ne', hk]
    simp only [opM, m, e1, e2]; rfl
  have p6 : O.opc .callEx [.obj (.raw f), .tup (self :: req :: rest), m] none u4 =
      callRaw (call C d) f (self :: req :: rest) more u4 := by
    rw [← hO, opc_callEx, gate_live h4]
    have e1 : u4.cell (s.next + 1) = some (.dict kvs) := by simp only [u4, cell_same]
    have e2 : kwOf u4 m = some more := by simp only [kwOf, m, e1]; exact hm
    simp only [opM, e2]; rfl
  have s0 := step_plain O guarded_code 0 1 [] rfl rfl
  have s1 := step_plain O guarded_code 1 2 [] rfl rfl
  have s2 := step_plain O guarded_code 2 3 [.loc .deref 5] rfl rfl
  have s3 := step_plain O guarded_code 3 4 [.pur .null] rfl rfl
  have s4 := step_plain O guarded_code 4 5 [.loc .fast 0, .loc .fast 1] rfl rfl
  have s5 := step_plain O guarded_code 5 6 [.pur (.op .list 2)] rfl rfl
  have s6 := step_plain O guarded_code 6 7 [.loc .fast 2] rfl rfl
  have s7 := step_plain O guarded_code 7 8 [.pur (.into .listExtend 1 0)] rfl rfl
  have s8 := step_plain O guarded_code 8 9 [.pur (.op .listToTuple 1)] rfl rfl
  have s9 := step_plain O guarded_code 9 10 [.pur (.op .dict 0)] rfl rfl
  have s10 := step_plain O guarded_code 10 11 [.loc .fast 3] rfl rfl
  have s11 := step_plain O guarded_code 11 12 [.pur (.into .dictMerge 1 0)] rfl rfl
  have s12 := step_plain O guarded_code 12 13 [.pur (.callEx true)] rfl rfl
  have s13 := step_plain O guarded_code 13 14 [.loc .set 4] rfl rfl
  have s14 := step_plain O guarded_code 14 15 [.loc .fast 0] rfl rfl
  have s15 := step_plain O guarded_code 15 25 [.pur (.method n!"_publish")] rfl rfl
  have s25 := step_plain O guarded_code 25 26 [.loc .fast 1] rfl rfl
  have s26 := step_plain O guarded_code 26 36 [.pur (.op (.attr n!"serial") 1)] rfl rfl
  have s36 := step_plain O guarded_code 36 40 [.pur (.call 1)] rfl rfl
  have s40 := step_plain O guarded_code 40 41 [.pur .pop] rfl rfl
  have s41 := step_plain O guarded_code 41 42 [.loc .fast 4] rfl rfl
  have s42 := step_plain O guarded_code 42 43 [.pur .ret] rfl rfl
  have final : ∀ (o : Outcome Obj) (t : St) n, steps (guarded_code.step O) n (.done o t) = .done o t :=
    fun o t n => steps_final (code_absorb O guarded_code) rfl n
  let L : Nat → Option V := fun i =>
    if i < 4 then [self, req, .tup rest, .obj (.ref k)][i]? else if 5 ≤ i then [Val.obj (.fixed (.obj (.raw f)))][i - 5]? else none
  have st : guarded_code.start [self, req, .tup rest, .obj (.ref k)] [.obj (.fixed (.obj (.raw f)))] s = .run 0 ⟨[], L, none, s⟩ := rfl
  have l0 : L 0 = some self := rfl
  have l1 : L 1 = some req := rfl
  have l2 : L 2 = some (.tup rest) := rfl
  have l3 : L 3 = some (.obj (.ref k)) := rfl
  have l5 : L 5 = some (.obj (.fixed (.obj (.raw f)))) := rfl
  have pc : ∀ s, O.cellGet (.obj (.fixed (.obj (.raw f)))) s = some (.obj (.raw f)) := fun s => by rw [← hO]; rfl
  clear_value L
  simp only [Code.run, st, steps, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, execs, exec, lexec, pexec, Act.withL, Act.cfg, push, drop,
    takeVals, l0, l1, l2, l3, l5, pc, p1, p2, p3, p4, p5, p6, List.nil_append, List.cons_append, List.getElem?_cons_zero] at key
  have fin : ∀ o t, guarded_code.step O (.done o t) = .done o t := fun _ _ => rfl
  show _ = match callRaw (call C d) f (self :: req :: rest) more u4 with
    | (.ok v, s) => publishing C (call C d) self req v s
    | r => r
  generalize callRaw (call C d) f (self :: req :: rest) more u4 = o at key ⊢
  rcases o with ⟨e | v, t⟩
  · exact key (.exc e) t (by simp only [unwind, fin])
  have set4 : ∀ i, i ≠ 4 → Env.set L 4 (some v) i = L i := fun i n => by simp only [Env.set, n, ite_false]
  have g0 : Env.set L 4 (some v) 0 = some self := (set4 0 (by decide)).trans l0
  have g1 : Env.set L 4 (some v) 1 = some req := (set4 1 (by decide)).trans l1
  have g4 : Env.set L 4 (some v) 4 = some v := by simp only [Env.set, ite_true]
  have q1 : O.method n!"_publish" self none t = gate (methodV n!"_publish" self) t := by rw [← hO]; rfl
  have q2 : ∀ t, O.opc (.attr n!"serial") [req] none t = gate (attrV n!"serial" req) t := fun t => by
    rw [← hO, opc_attr]; rfl
  have q3 : ∀ vs t, O.opc .call vs none t = gate (opM C (call C d) .guarded noYield .call vs) t := fun vs t => by
    rw [← hO, opc_call]
  simp only [s13, s14, s15, execs, exec, lexec, pexec, Act.withL, Act.cfg, g0, q1] at key
  dsimp only
  unfold publishing
  generalize gate (methodV n!"_publish" self) t = o at key ⊢
  rcases o with ⟨e | ⟨g, w⟩, t⟩
  · exact key (.exc e) t (by simp only [unwind, fin])
  cases w
  all_goals
    simp only [s25, s26, execs, exec, lexec, pexec, Act.withL, Act.cfg, push, takeVals, g1, q2, List.nil_append] at key
    dsimp only
    generalize gate (attrV n!"serial" req) t = o at key ⊢
    rcases o with ⟨e | n, t⟩
    · exact key (.exc e) t (by simp only [unwind, fin])
    simp only [s36, execs, exec, pexec, Act.withL, Act.cfg, push, takeVals, selfArgs, q3, List.nil_append, List.cons_append] at key
    dsimp only [Option.toList, List.nil_append, List.cons_append]
    generalize gate (opM C (call C d) .guarded noYield .call _) t = o at key ⊢
    rcases o with ⟨e | r, t⟩
    · exact key (.exc e) t (by simp only [unwind, fin])
    exact key (.ret v) t (by simp only [s40, s41, s42, execs, exec, lexec, pexec, Act.withL, Act.cfg, g4])

/-- What a command needs besides the controller in relation: no open transaction on its three connections, sound rows,
and in an undisturbed run numbers that fit into the columns: the epoch, and the marks after `ma` and `mb` more steps. -/
structure Ready (q : Prop) (c : CAdr) (s : St) (w : World) (ma mb : Nat) : Prop where
  below : ∀ t ∈ s.txns, t.1 < s.next
  pol : s.txns.lookup c.pol = none
  a : s.txns.lookup c.a.db = none
  b : s.txns.lookup c.b.db = none
  sound : q → Sound w
  depth : q → w.ctl.depth < 9223372036854775808
  marks : q → (w.handle w.ctl.a).mark + ma < 9223372036854775808 ∧ (w.handle w.ctl.b).mark + mb < 9223372036854775808
  loadedA : q → c.a.loaded = 0
  loadedB : q → c.b.loaded = 0

section
variable {q : Prop} {c : CAdr} {s s' : St} {w w' : World} {ma mb ka kb na nb : Nat}

theorem Ready.mono (h : Ready q c s w ma mb) (k1 : ka ≤ ma) (k2 : kb ≤ mb) : Ready q c s w ka kb :=
  ⟨h.below, h.pol, h.a, h.b, h.sound, h.depth, fun x => ⟨by have := (h.marks x).1; omega, by have := (h.marks x).2; omega⟩,
    h.loadedA, h.loadedB⟩

/-- After a method that has made `ka` and `kb` steps. -/
theorem Ready.after (h : Ready q c s w (ka + ma) (kb + mb)) (p : PostC ka kb c s w s' w') : Ready q c s' w' ma mb := by
  have ea : w'.ctl.a = w.ctl.a := by rw [p.same]
  have eb : w'.ctl.b = w.ctl.b := by rw [p.same]
  have ed : w'.ctl.depth = w.ctl.depth := by rw [p.same]
  have t := p.grow.txns
  refine ⟨by rw [t]; exact fun x k => Nat.lt_of_lt_of_le (h.below x k) p.grow.next, by rw [t]; exact h.pol, by rw [t]; exact h.a,
    by rw [t]; exact h.b, fun x => p.sound (h.sound x), fun x => by rw [ed]; exact h.depth x, fun x => ?_, h.loadedA, h.loadedB⟩
  have := h.marks x; have := p.marks
  rw [ea, eb]; omega

/-- **`@_guard`** around a function that has authorized the request. The function starts in a state `t` with a few more objects:
the arguments that `guarded` has collected. -/
theorem guard_call {α : Type} {op : HM α} {C : Crypto} {d : Nat} {f : Fn} {req : Loose Request} {rest : List V}
    {KK : α → V → Prop} (hf : f.info.deco = .guard)
    (hb : bindArgs f.info (.obj (.ref c.obj) :: requestV req :: rest) [] = some (.obj (.ref c.obj) :: requestV req :: rest))
    (h : s.mode = .live) (hw : Files s.world w) (hc : Ct s w c na nb) (R : Ready q c s w ma mb)
    (k : ∀ t, More s t → Ct t w c na nb → Ready q c t w ma mb →
      Ends q t.txns op w (supply t.env) (fun x v s' w' => KK x v ∧ Asked req (serialOf req) ∧ PostC ma mb c t w s' w')
        (fun s' w' => PostC ma mb c t w s' w') (call C (d + 4) f none noYield (.obj (.ref c.obj) :: requestV req :: rest) [] t)) :
    Ends q s.txns (Host.Controller.guard req op) w (supply s.env) (fun x v s' w' => KK x v ∧ PostC ma mb c s w s' w')
      (fun s' w' => PostC ma mb c s w s' w')
      (callFn (call C (d + 5)) f (.obj (.ref c.obj) :: requestV req :: rest) [] s) := by
  have e1 : callFn (call C (d + 5)) f (.obj (.ref c.obj) :: requestV req :: rest) [] s =
      call C (d + 5) .guarded none noYield [.obj (.ref c.obj), requestV req, .tup rest, .obj (.ref s.next)]
        [.obj (.fixed (.obj (.raw f)))] (s.alloc (.dict [])) := by
    unfold callFn; rw [hf]; rfl
  rw [e1, guarded_run C (d + 4) f _ _ rest [] [] (s.alloc (.dict [])) s.next h (cell_new s _) (Nat.lt_succ_self _) rfl]
  have mr : More s (gathered (.obj (.ref c.obj) :: requestV req :: rest) [] (s.alloc (.dict []))) :=
    ((((More.refl s).alloc _).alloc _).setCell _ _ (Nat.le_succ _) |>.alloc _).setCell _ _ (by show s.next ≤ s.next + 1 + 1; omega)
  generalize gathered (.obj (.ref c.obj) :: requestV req :: rest) [] (s.alloc (.dict [])) = t at mr
  have e2 : callRaw (call C (d + 4)) f (.obj (.ref c.obj) :: requestV req :: rest) [] t =
      call C (d + 4) f none noYield (.obj (.ref c.obj) :: requestV req :: rest) [] t := by
    unfold callRaw; rw [hb]; dsimp only; rw [hf]
  rw [e2]
  have ct : Ct t w c na nb := hc.along (fun i x => mr.cell (hc.below i x)) mr.grow.next rfl rfl rfl
  have p0 : PostC 0 0 c s w t w := ⟨by rw [mr.world]; exact hw, ⟨mr.grow.next, fun i x _ => mr.cell x, mr.grow.txns, mr.grow.out, mr.grow.saves⟩,
    ⟨na, nb, ct⟩, rfl, id, fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
  have Rt : Ready q c t w ma mb := (R.mono (ka := 0 + ma) (kb := 0 + mb) (by omega) (by omega)).after p0
  replace k := k t mr ct Rt
  have wide : ∀ {s' w'}, PostC ma mb c t w s' w' → PostC ma mb c s w s' w' := fun p => p0.trans p (by omega) (by omega)
  unfold Host.Controller.guard
  rw [← mr.grow.txns, ← mr.env]
  rcases hrun : call C (d + 4) f none noYield (.obj (.ref c.obj) :: requestV req :: rest) [] t with ⟨v | v, s1⟩
  · -- the function has raised
    rw [hrun] at k
    rcases k with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · exact .raises m qu x (.bind_raised r) (wide e)
    · exact .gone m (.bind_died r) e
  · rw [hrun] at k
    obtain ⟨m1, q1, x, w1, r, hk, asked, p1⟩ := k
    have R1 := (Rt.mono (ka := ma + 0) (kb := mb + 0) (Nat.le_refl _) (Nat.le_refl _)).after p1
    obtain ⟨na1, nb1, c1⟩ := p1.ct
    refine Ends.step r ?_
    have hv : attrV n!"serial" (requestV req) s1 = (.ok (nat (serialOf req)), s1) := asked.serial s1
    obtain ⟨n, hp⟩ := c1.pc
    have hm : methodV n!"_publish" (.obj (.ref c.obj)) s1 = (.ok (.obj (.fn .Controller_publish), some (.obj (.ref c.obj))), s1) := by
      unfold methodV; dsimp only; rw [hp.obj]; rfl
    have ho : opM C (call C (d + 4)) .guarded noYield .call [.obj (.fn .Controller_publish), .obj (.ref c.obj), nat (serialOf req)] s1 =
        call C (d + 4) .Controller_publish none noYield [.obj (.ref c.obj), nat (serialOf req), .tup (([] : List Nat).map nat)] [] s1 := rfl
    simp only [publishing, gate_live m1, hv, hm, Option.toList, List.cons_append, List.nil_append, ho]
    have pub := raw_publish q C d noYield s1 w1 m1 q1 p1.files R1.below c na1 nb1 c1 R1.pol (serialOf req) []
      R1.sound (fun k => ⟨⟨R1.depth k, asked.small, (R1.marks k).1, (R1.marks k).2⟩, fun _ x => by cases x⟩)
    rcases hpub : call C (d + 4) .Controller_publish none noYield
      [.obj (.ref c.obj), nat (serialOf req), .tup (([] : List Nat).map nat)] [] s1 with ⟨v2 | v2, s2⟩
    · rw [hpub] at pub
      rcases pub with ⟨m, qu, x2, w2, r2, e⟩ | ⟨m, w2, r2, e⟩
      · exact .raises m qu x2 (.bind_raised r2) (wide (p1.trans (e.postC c1) (Nat.le_refl _) (Nat.le_refl _)))
      · refine .gone m (.bind_died r2) ?_
        rw [← p1.grow.txns]; exact e
    · rw [hpub] at pub
      obtain ⟨m2, q2, _, w2, r2, _, p2⟩ := pub
      exact .returns m2 q2 (.bind r2 (.pure _)) ⟨hk, wide (p1.trans (p2.postC c1) (Nat.le_refl _) (Nat.le_refl _))⟩
end

end BCRun
