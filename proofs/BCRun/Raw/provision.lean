import BCRun.Raw.provisionSeed
import BCRun.Args
import BCRun.Opened
import BCRun.Mark

set_option autoImplicit false

/-! `provision`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Part Store Slot New.part
  transaction raise mayRefuse cleanup)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

@[bc] theorem int_isInt : [Cls.int].any Cls.int.under = true := rfl

/-- `int + int - int` where the result is not negative. -/
theorem sub_cast {a b : Nat} (h : b ≤ a) : ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) := (Int.ofNat_sub h).symm

/-- The conditions on the numbers that Python tests before it creates the file. -/
structure Allotted (label depth starts cap : Nat) : Prop where
  word : label < 18446744073709551616
  real : label ≠ 0
  after : depth < label
  room : depth < cap
  capped : cap < 9223372036854775808
  least : 4 ≤ starts
  started : starts < 9223372036854775808
  range : label + cap - depth ≤ 18446744073709551616

/-- `limit is not None and (not isinstance(limit, int) or limit < 0)` for a limit. -/
def seedLimits_gen (C : Crypto) (k : Nat) (s : St) (xs : List Nat) :
    GenOf C .provision 0 [] k s (xs.map nat) (fun _ => boolV false) where
  tgt := .name n!"limit"
  itr := .tuple (.cons (.name n!"max_checks") (.cons (.name n!"max_answers") .nil))
  elt := provision_0_elt
  cx := provision_0_around
  c := provision_0_code
  same := provision_0_same
  code := rfl
  sc := ⟨[dot0, n!"limit"], [], provision_sc.fast, provision_0_around.imports⟩
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"limit" (some v), ha.set _, by simp only [bc], ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp only [bc, provision_0_elt, ht, Nat.not_lt_zero]

/-- The local variables of `provision` before it creates the file. -/
structure Provided (L : PyBC.Env Obj) (z : Slot) (role : Role) (seed : Bytes) (label a b : Nat) (o : Option Host.Opening)
    (depth starts cap : Nat) : Prop where
  path : L n!"path" = some (slotV z)
  role : L n!"role" = some (roleV role)
  seed : L n!"seed" = some (bytesV seed)
  direction : L n!"direction" = some direction
  profile : L n!"profile" = some (.obj .pilot6)
  session : L n!"session" = some (labelV label)
  checks : L n!"max_checks" = some (nat a)
  answers : L n!"max_answers" = some (nat b)
  anchor : L n!"anchor" = some (slotAnchorV z)
  strict : L n!"strict" = some (boolV true)
  status : L n!"status" = some (boolV false)
  opening : L n!"opening" = some (openingV o)
  depth : L n!"depth" = some (nat depth)
  whole : L n!"whole_batches" = some (boolV true)
  starts : L n!"rotation_starts" = some (nat starts)
  cap : L n!"session_cap" = some (nat cap)
  stream : L n!"stream" = some (boolV true)
  managed : L n!"managed" = some (boolV true)

set_option hygiene false in
/-- A test of the numbers that fails. -/
macro "fails" t:term : tactic => `(tactic| exact ⟨_, rfl, Or.inr ⟨fun x => $t, _, _, rfl, h, rfl, rfl, by
  first | exact .refl _ _ | exact ((Grow.refl _ _).alloc _).setCell _ _ (.inl (Nat.le_refl _))⟩⟩)

section
variable {z : Slot} {L : PyBC.Env Obj} {role : Role} {seed : Bytes} {label a b depth starts cap : Nat}
  {o : Option Host.Opening} {C : Crypto} {d : Nat} {y : Yield} {s : St}

/-- **The tests before the file is created.** They pass exactly when the seed has the length of the profile and the
numbers are allotted; otherwise the function raises. -/
theorem provision_tests (P : Provided L z role seed label a b o depth starts cap) (h : s.mode = .live) (cur : Option V) :
    ∃ r, evalSs (prims C (call C (d + 1)) .provision y) 40 provision_sc (takeS 8 provision_body) cur L s = some r ∧
      ((seed.length = 2272 ∧ Allotted label depth starts cap ∧ ∃ s', r = (.ok .go, L, s') ∧ s'.mode = .live ∧ s'.env = s.env ∧ s'.world = s.world ∧ Grow [] s s') ∨
       (¬(seed.length = 2272 ∧ Allotted label depth starts cap) ∧
          ∃ s' m, r = (.error (.obj (.exc .ValueError m)), L, s') ∧ s'.mode = .live ∧ s'.env = s.env ∧ s'.world = s.world ∧ Grow [] s s')) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩ := P
  simp only [provision_body, takeS]
  have rl : ∃ n : Name, roleV role = .lit (.str n) ∧ (n = n!"alice" ∨ n = n!"bob") := by cases role <;> exact ⟨_, rfl, by simp⟩
  obtain ⟨n, hn, hr⟩ := rl
  rw [hn] at p2
  have hr' : (decide (n = n!"alice") || decide (n = n!"bob")) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hr
  have q9 : Ops.isNone (slotAnchorV z) = false := rfl
  by_cases hs : seed.length = 2272
  rotate_left
  · ev [h, p1, p2, p3, p4, p5, p6, hr', hs]
    exact ⟨_, rfl, _, _, rfl, h, rfl, rfl, .refl _ _⟩
  by_cases l1 : label < 18446744073709551616
  rotate_left
  · ev [h, p1, p2, p3, p4, p5, p6, hr', hs, l1]
    fails l1 x.word
  ev [h, p1, p2, p3, p4, p5, p6, p7, p8, hr', hs, l1, direction, provision_0_gens]
  search seedLimits_gen C s.next _ [a, b], fun _ => false
  by_cases l4 : depth < cap
  rotate_left
  · ev [h, p5, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4]
    fails l4 x.room
  by_cases l5 : cap < 9223372036854775808
  rotate_left
  · ev [h, p5, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5]
    fails l5 x.capped
  by_cases l6 : 4 ≤ starts
  rotate_left
  · ev [h, p5, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6]
    fails l6 x.least
  by_cases l7 : starts < 9223372036854775808
  rotate_left
  · ev [h, p5, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6, l7]
    fails l7 x.started
  by_cases l2 : label = 0
  · replace l2 : (label = 0) = True := eq_true l2
    ev [h, p4, p5, p6, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6, l7, l1, direction, label_isZero, l2]
    fails x.real (of_eq_true l2)
  have ls : ((label + cap : Nat) : Int) - ((depth : Nat) : Int) = ((label + cap - depth : Nat) : Int) := sub_cast (by omega)
  by_cases l8 : 18446744073709551616 < label + cap - depth
  · ev [h, p4, p5, p6, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6, l7, l1, direction, label_isZero, l2, ls, l8]
    fails Nat.not_le_of_lt l8 x.range
  by_cases l3 : label ≤ depth
  · ev [h, p4, p5, p6, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6, l7, l1, direction, label_isZero, l2, ls, l8, l3]
    fails Nat.not_lt_of_le l3 x.after
  ev [h, p4, p5, p6, p7, p8, p9, p10, p11, p13, p14, p15, p16, p17, p18, List.any_cons, List.any_nil, Bool.false_or, q9, eqV_pilot6, Nat.zero_le, l4, l5, l6, l7, l1, direction, label_isZero, l2, ls, l8, l3]
  exact ⟨_, rfl, .inl ⟨⟨l1, l2, Nat.lt_of_not_le l3, l4, l5, l6, l7, Nat.le_of_not_lt l8⟩, _, rfl, h, rfl, rfl,
    ((Grow.refl _ _).alloc _).setCell _ _ (.inl (Nat.le_refl _))⟩⟩
end

section
variable {q : Prop} {w : World} {u : Supply}
theorem runs_may : Runs q mayRefuse w u (.ok ()) w u := by unfold mayRefuse; exact .done rfl
theorem may_refused (nq : ¬q) : Runs q mayRefuse w u .raised w u := by unfold mayRefuse; exact .refused nq
theorem may_lost (nq : ¬q) : Runs q mayRefuse w u .died w u := by unfold mayRefuse; exact .lost nq
end

section
open Lean Elab Tactic Meta
/-- `calleeL` for any operation `c` with `h : Ends q txns t w u K E c`. What `E` gives after an exception is left to
prove; the rest of the body comes first. -/
elab "partL" h:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c := (← instantiateMVars (← inferType e)).appArg!
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Done 3 do throwError "no evaluation{indentExpr target}"
  let out ← kabstract target.appArg! c
  unless out.hasLooseBVars do throwError "the evaluation has not reached the operation{indentExpr c}"
  let F ← Term.exprToSyntax (.lam `out (← inferType c) out .default)
  let hc ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.calleeL (F := $F) $hc ?_ ?_ ?_ ?_ ?_
      | refine Done.callee (F := $F) $hc ?_ ?_ ?_ ?_ ?_
    all_goals beta_target
    · first | rfl | assumption
    · left
    rotate_left
    intro _ _ _ _ _ hx hE
    first
      | refine ⟨_, _, rfl, hx, ?_⟩
      | refine ⟨_, rfl, hx, ?_⟩
    revert hE
    clear hx
    rotate_left
    · intros; first | exact ⟨_, _, rfl⟩ | exact ⟨_, rfl⟩)))
end

/-- The files without those of the slot. -/
def wiped : Slot → World → World
  | .final r, w => {w with store := Host.put w.store r none, anchor := Host.put w.anchor r none}
  | .staged r, w => {w with staged := Host.put w.staged r none, stagedAnchor := Host.put w.stagedAnchor r none}

/-- What `provision` leaves behind in any case: the files of the slot are the only ones that may have changed, and
memory that was in use has not changed. -/
structure Beside (z : Slot) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : Files s'.world w'
  grow : Grow [] s s'
  rest : wiped z w' = wiped z w

/-- The anchor file of the slot. -/
def markOf : Slot → World → Option (Nat × Nat)
  | .final r, w => w.anchor r
  | .staged r, w => w.stagedAnchor r

/-- The database file of the slot exists. -/
def taken : Slot → World → Bool
  | .final r, w => (w.store r).isSome
  | .staged r, w => (w.staged r).isSome

/-- A state that differs in the files only. -/
structure Wrote (z : Slot) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  state : ∃ e y, s' = (s.setEnv e).setWorld y
  files : Files s'.world w'
  rest : wiped z w' = wiped z w

section
variable {q : Prop} {w : World} {u : Supply} {z : Slot} {s : St}

theorem wiped_begun (z : Slot) (w : World) : wiped z (z.begun w) = wiped z w := by cases z <;> simp [wiped, Slot.begun]
theorem wiped_fill (z : Slot) (w : World) (x : Store) : wiped z (z.fill w x) = wiped z w := by cases z <;> simp [wiped, Slot.fill]
theorem wiped_marked (z : Slot) (w : World) (m : Nat × Nat) : wiped z (z.marked w m) = wiped z w := by
  cases z <;> simp [wiped, Slot.marked]
theorem wiped_erased (z : Slot) (w : World) : wiped z (z.erased w) = wiped z w := by cases z <;> simp [wiped, Slot.erased]

theorem taken_eq (f : Files s.world w) (z : Slot) : taken z s.world = taken z w := by
  cases z <;> simp only [taken, f.store, f.staged]
theorem taken_store {a : World} (h : taken z a = false) : storeIn a (New.part z) = none := by
  cases z <;> simp only [taken, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h <;>
    simp only [New.part, storeIn, h, Option.getD_none]

theorem createFile_slot (z : Slot) (a : World) : createFile (slotPlace z) a =
    if taken z a then .error .FileExistsError else .ok (z.begun a) := by
  cases z <;> rfl

theorem create_taken (h : taken z w = true) : Runs q (Host.New.create z) w u .raised w u := by
  cases z <;> unfold Host.New.create <;> refine .bind (.done rfl) ?_ <;> simp only [taken] at h <;> rw [ite_eq_left h] <;> exact .raise
theorem create_free (h : taken z w = false) : Runs q (Host.New.create z) w u (.ok ()) (z.begun w) u := by
  cases z <;> unfold Host.New.create <;> refine .bind (.done rfl) ?_ <;> simp only [taken] at h <;>
    simp only [h, Bool.false_eq_true, ite_false]
  · exact .pure _
  · exact .durable
theorem create_refused (nq : ¬q) : Runs q (Host.New.create z) w u .raised w u := by
  cases z <;> unfold Host.New.create <;> exact .bind_raised (.refused nq)
theorem create_lost (nq : ¬q) : Runs q (Host.New.create z) w u .died w u := by
  cases z <;> unfold Host.New.create <;> exact .bind_died (.lost nq)
theorem create_late (nq : ¬q) (h : taken z w = false) : Runs q (Host.New.create z) w u .raised (z.begun w) u := by
  cases z
  · exact create_refused nq
  · unfold Host.New.create
    refine .bind (.done rfl) ?_
    simp only [taken] at h
    simp only [h, Bool.false_eq_true, ite_false]
    exact .durable_late nq
theorem create_lostLate (nq : ¬q) (h : taken z w = false) : Runs q (Host.New.create z) w u .died (z.begun w) u := by
  cases z
  · exact create_lost nq
  · unfold Host.New.create
    refine .bind (.done rfl) ?_
    simp only [taken] at h
    simp only [h, Bool.false_eq_true, ite_false]
    exact .durable_lostLate nq

/-- **`path.open("xb")`.** -/
theorem created (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) :
    Ends q s.txns (Host.New.create z) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ taken z w = false ∧ w' = z.begun w ∧ ∃ e, s' = (s.setEnv e).setWorld (z.begun s.world))
      (Wrote z s w) (durably (createFile (slotPlace z)) s) := by
  have c := createFile_slot z s.world
  by_cases t : taken z w = true
  · rw [taken_eq f, t] at c
    rcases durably_error c rfl with ⟨e, c', h1, h2, h3, h4⟩ | ⟨e, h1, he⟩ <;> rw [h1]
    · exact Ends.exc h3 h (h4 _ hq) ⟨c', [], rfl, h2⟩ (create_taken t) ⟨⟨e, _, rfl⟩, f, rfl⟩
    · exact Ends.lost he hq rfl rfl create_lost f.undone
  · replace t := Bool.eq_false_iff.mpr t
    rw [taken_eq f, t] at c
    rcases durably_split c with ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ <;> rw [h1]
    · exact Ends.ret he.supply h (he.next hq) (create_free t) ⟨rfl, t, rfl, e, rfl⟩
    · exact Ends.refused he hq rfl h (isExc _ _) create_refused ⟨⟨e, _, rfl⟩, f, rfl⟩
    · exact Ends.refused he hq rfl h (isExc _ _) (fun nq => create_late nq t) ⟨⟨e, _, rfl⟩, f.begun z, wiped_begun z w⟩
    · exact Ends.lost he hq rfl rfl create_lost f.undone
    · exact Ends.lost he hq rfl rfl (fun nq => create_lostLate nq t) (f.begun z).undone

/-- **`path.unlink()`** for a file that exists. -/
theorem removed (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (there : unlinkFile (slotPlace z) s.world = .ok (z.erased s.world)) :
    Ends q s.txns (Host.New.remove z) w (supply s.env) (fun _ v s' w' => v = noneV ∧ Wrote z s w s' w')
      (Wrote z s w) (durably (unlinkFile (slotPlace z)) s) := by
  have r : Host.New.remove z = Host.durable z.erased := by cases z <;> rfl
  rw [r]
  rcases durably_split there with ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ <;> rw [h1]
  · exact Ends.ret he.supply h (he.next hq) .durable ⟨rfl, ⟨e, _, rfl⟩, f.erased z, wiped_erased z w⟩
  · exact Ends.refused he hq rfl h (isExc _ _) .durable_refused ⟨⟨e, _, rfl⟩, f, rfl⟩
  · exact Ends.refused he hq rfl h (isExc _ _) .durable_late ⟨⟨e, _, rfl⟩, f.erased z, wiped_erased z w⟩
  · exact Ends.lost he hq rfl rfl .durable_lost f.undone
  · exact Ends.lost he hq rfl rfl .durable_lostLate (f.erased z).undone

theorem putAnchor_slot (z : Slot) (x : Nat × Nat) (a : World) : putAnchor (slotAnchor z) x false a = .ok (z.marked a x) := by
  cases z <;> rfl
theorem putAnchor_new (z : Slot) (x : Nat × Nat) (a : World) : putAnchor (slotAnchor z) x true a =
    if (markOf z a).isSome then .error .FileExistsError else .ok (z.marked a x) := by
  cases z <;> simp only [putAnchor, slotAnchor, markOf, Bool.true_and] <;> rfl
theorem anchor_def (z : Slot) (i : Nat) : Host.New.anchor z i =
    (Host.durable fun w => z.marked w (0, 0)) >>= fun _ => Host.durable fun w => z.marked w (i, 0) := by cases z <;> rfl
theorem marked_marked (z : Slot) (w : World) (m n : Nat × Nat) : z.marked (z.marked w m) n = z.marked w n := by
  cases z <;> simp [Slot.marked]

/-- **`write_durably(anchor, ..)`** for a new file. -/
theorem anchored_new (i : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (free : q → markOf z s.world = none) :
    Ends q s.txns (Host.New.anchor z i) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ w' = z.marked w (i, 0) ∧ ∃ e, s' = (s.setEnv e).setWorld (z.marked s.world (i, 0)))
      (fun s' w' => Wrote z s w s' w' ∧ (s'.world = s.world ∨ ∃ m, s'.world = z.marked s.world m))
      (andNext (durably (putAnchor (slotAnchor z) (0, 0) true) s) (durably (putAnchor (slotAnchor z) (i, 0) false))) := by
  rw [anchor_def]
  have c := putAnchor_new z (0, 0) s.world
  unfold andNext
  by_cases t : (markOf z s.world).isSome = true
  · rw [t] at c
    have nq : ¬q := fun x => by rw [free x] at t; exact nomatch t
    rcases durably_error c rfl with ⟨e, c', h1, h2, h3, h4⟩ | ⟨e, h1, he⟩ <;> rw [h1]
    · exact Ends.exc h3 h (h4 _ hq) ⟨c', [], rfl, h2⟩ (.bind_raised (.durable_refused nq)) ⟨⟨⟨e, _, rfl⟩, f, rfl⟩, .inl rfl⟩
    · exact Ends.lost he hq rfl rfl (fun nq => .bind_died (.durable_lost nq)) f.undone
  · replace t := Bool.eq_false_iff.mpr t
    rw [t] at c
    rcases durably_split c with ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ | ⟨e, h1, he⟩ <;> rw [h1]
    · have f1 := f.marked z (0, 0)
      have q1 := he.next hq
      have c1 : putAnchor (slotAnchor z) (i, 0) false ((s.setEnv e).setWorld (z.marked s.world (0, 0))).world =
          .ok (z.marked s.world (i, 0)) := by rw [putAnchor_slot]; exact congrArg Except.ok (marked_marked ..)
      dsimp only
      rcases durably_split c1 with ⟨e2, h1, h2⟩ | ⟨e2, h1, h2⟩ | ⟨e2, h1, h2⟩ | ⟨e2, h1, h2⟩ | ⟨e2, h1, h2⟩ <;> rw [h1]
      · exact Ends.ret (h2.supply.trans he.supply) h (h2.next q1) (.bind .durable .durable)
          ⟨rfl, marked_marked .., e2, rfl⟩
      · exact Ends.refused h2 q1 he.supply h (isExc _ _) (fun nq => .bind .durable (.durable_refused nq)) ⟨⟨⟨e2, _, rfl⟩, f1, wiped_marked ..⟩, .inr ⟨_, rfl⟩⟩
      · refine Ends.refused h2 q1 he.supply h (isExc _ _) (fun nq => .bind .durable (.durable_late nq)) ⟨⟨⟨e2, _, rfl⟩, ?_, ?_⟩, .inr ⟨_, rfl⟩⟩
        · rw [marked_marked]; exact f.marked z _
        · rw [marked_marked]; exact wiped_marked ..
      · exact Ends.lost h2 q1 he.supply rfl (fun nq => .bind .durable (.durable_lost nq)) f1.undone
      · refine Ends.lost h2 q1 he.supply rfl (fun nq => .bind .durable (.durable_lostLate nq)) ?_
        rw [marked_marked]; exact (f.marked z _).undone
    · exact Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (.durable_refused nq)) ⟨⟨⟨e, _, rfl⟩, f, rfl⟩, .inl rfl⟩
    · exact Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (.durable_late nq)) ⟨⟨⟨e, _, rfl⟩, f.marked z _, wiped_marked ..⟩, .inr ⟨_, rfl⟩⟩
    · exact Ends.lost he hq rfl rfl (fun nq => .bind_died (.durable_lost nq)) f.undone
    · exact Ends.lost he hq rfl rfl (fun nq => .bind_died (.durable_lostLate nq)) (f.marked z _).undone
end

section
variable {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {w : World} {u : Supply} {o : RS (Flow Obj)}
  {h : V → PyBC.Env Obj → St → RS (Flow Obj)} {els : PyBC.Env Obj → St → RS (Flow Obj)}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E E' : PyBC.Env Obj → St → World → Prop}

/-- `try_cleanup` with an `else` that closes something: it does nothing in the translation. -/
theorem try_cleanup_else {t : HM α} {z : HM Unit} {K' : α → Flow Obj → PyBC.Env Obj → St → World → Prop}
    (hb : Done (EndsL q txns t w u K E) o)
    (hh : ∀ v L s w1, s.mode = .live → (q → Quiet s.env) → IsExc v → E L s w1 →
      Done (EndsL q txns (z >>= fun _ => (raise : HM α)) w1 (supply s.env) K' E') (h v L s))
    (hels : ∀ x fl L s w1, s.mode = .live → K x fl L s w1 → fl = .go ∧
      ∃ L' s', els L s = some (.ok .go, L', s') ∧ s'.mode = .live ∧ s'.env = s.env ∧ K' x .go L' s' w1)
    (hgone : ∀ v L s, s.mode = .dead → ∃ v' L', h v L s = some (.error v', L', s)) :
    Done (EndsL q txns (cleanup t z) w u K' E') (tryS h els o) := by
  obtain ⟨⟨v | fl, L, s⟩, rfl, hb⟩ := hb
  · rcases hb with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨⟨v' | fl, L', s'⟩, ho, k⟩ := hh v L s w1 m qu x e
      · refine ⟨_, ho, ?_⟩
        rcases k with ⟨m, qu, x, w2, r2, e2⟩ | ⟨m, w2, r2, e2⟩
        · exact .inl ⟨m, qu, x, w2, .cleanup_then r r2, e2⟩
        · exact .inr ⟨m, w2, .cleanup_then r r2, e2⟩
      · refine ⟨_, ho, ?_⟩
        obtain ⟨m, qu, x, w2, r2, e2⟩ := k
        exact ⟨m, qu, x, w2, .cleanup_then r r2, e2⟩
    · obtain ⟨v', L', ho⟩ := hgone v L s m
      exact ⟨_, ho, .inr ⟨m, w1, .cleanup_died r, e⟩⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hb
    obtain ⟨rfl, L', s', h1, h2, h3, h4⟩ := hels _ _ _ _ _ m e
    exact ⟨_, h1, h2, fun x => by rw [h3]; exact qu x, x, w1, .cleanup_ok (by rw [h3]; exact r), h4⟩
end

/-- The last statement of a body. -/
theorem last_stmt (O : Ops Obj St) (n : Nat) (sc : Scope) (cur : Option V) (r : RS (Flow Obj)) :
    thenS r (next fun L s => evalSs O n sc .nil cur L s) = r := by
  rcases r with _ | ⟨_ | _ | _, L, s⟩ <;> first | rfl | (simp only [bc])

/-- The new connection `i` outside a transaction, the files are `x`. -/
structure Linked (z : Slot) (i : Nat) (s : St) (x : World) (s1 : St) : Prop where
  mode : s1.mode = .live
  conn : ∃ n, s1.cell i = some (.conn (New.part z) true n)
  low : s.next ≤ i
  next : i < s1.next
  world : s1.world = x
  grow : Grow [] s s1

section
variable {z : Slot} {i : Nat} {s s1 : St} {x a : World}
theorem Linked.setEnv (k : Linked z i s x s1) (e : HEnv) : Linked z i s x (s1.setEnv e) :=
  ⟨k.mode, k.conn, k.low, k.next, k.world, k.grow.setEnv e⟩
theorem Linked.alloc (k : Linked z i s x s1) (c : Cell) : Linked z i s x (s1.alloc c) := by
  obtain ⟨m, ⟨n, hc⟩, l, x, w, g⟩ := k
  exact ⟨m, ⟨n, (by rw [cell_alloc, ite_eq_right (by omega)]; exact hc)⟩, l, Nat.lt_succ_of_lt x, w, g.alloc c⟩
/-- `BEGIN` has been done. -/
theorem Linked.begin (k : Linked z i s a s1) (e : HEnv) :
    Seed z i ((i, New.part z, s1.world) :: s1.txns) a s a ((s1.setEnv e).setTxns ((i, New.part z, s1.world) :: s1.txns)) :=
  ⟨k.mode, k.conn, rfl, ⟨k.grow.next, k.grow.cells, rfl, k.grow.out, k.grow.saves⟩, k.low, k.next, k.world, z.restore_self a⟩
/-- The transaction is over, whatever the end. -/
theorem Linked.over {T : List (Nat × Part × World)} (m : s1.mode = .live) (c : ∃ n, s1.cell i = some (.conn (New.part z) true n))
    (g : Grow [] s (s1.setTxns s.txns)) (l : s.next ≤ i) (n : i < s1.next) (hT : T = s.txns) (e : HEnv) (x : World) :
    Linked z i s x (s1.closed e x T) := by
  subst hT
  exact ⟨m, c, l, n, rfl, ⟨g.next, g.cells, rfl, g.out, g.saves⟩⟩
end

/-- A setting of the connection. -/
@[bc] theorem runSql_sync (z : Slot) (a : World) : runSql (New.part z) n!"PRAGMA synchronous=FULL" [] a = .rows [] := by cases z <;> rfl
@[bc] theorem runSql_erase (z : Slot) (a : World) : runSql (New.part z) n!"PRAGMA secure_delete=ON" [] a = .rows [] := by cases z <;> rfl

theorem Beside.trans {z : Slot} {s s1 s2 : St} {w w1 w2 : World} (a : Beside z s w s1 w1) (b : Beside z s1 w1 s2 w2) :
    Beside z s w s2 w2 := ⟨b.files, a.grow.trans b.grow, b.rest.trans a.rest⟩
theorem Wrote.beside {z : Slot} {s s1 : St} {w w1 : World} (a : Wrote z s w s1 w1) : Beside z s w s1 w1 := by
  obtain ⟨⟨e, y, rfl⟩, f, r⟩ := a
  exact ⟨f, ⟨Nat.le_refl _, fun _ _ _ => rfl, rfl, rfl, List.suffix_rfl⟩, r⟩
theorem Beside.setCell {z : Slot} {s s1 : St} {w w1 : World} (a : Beside z s w s1 w1) {i : Nat} (c : Cell) (h : s.next ≤ i) :
    Beside z s w (s1.setCell i c) w1 := ⟨a.files, a.grow.setCell i c (.inl h), a.rest⟩

@[bc] theorem partOf_slot (z : Slot) : partOf (slotPlace z) = some (New.part z) := by cases z <;> rfl

/-- The connection of the function, if there is one, and the files of the slot when the body of `try` is left by an exception. -/
structure Halfway (z : Slot) (s : St) (w : World) (L : PyBC.Env Obj) (s' : St) (w' : World) : Prop where
  beside : Beside z s w s' w'
  path : L n!"path" = some (slotV z)
  there : unlinkFile (slotPlace z) s'.world = .ok (z.erased s'.world)
  db : L n!"db" = some noneV ∨ ∃ i m, L n!"db" = some (.obj (.ref i)) ∧ s.next ≤ i ∧ s'.cell i = some (.conn (New.part z) true m) ∧
    s'.txns.lookup i = none

theorem Linked.half {z : Slot} {i : Nat} {s s1 : St} {x w w1 : World} {L : PyBC.Env Obj} (k : Linked z i s x s1) (f : Files x w1)
    (r : wiped z w1 = wiped z w) (t : unlinkFile (slotPlace z) x = .ok (z.erased x)) (hp : L n!"path" = some (slotV z))
    (hd : L n!"db" = some (.obj (.ref i))) (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none) : Halfway z s w L s1 w1 := by
  obtain ⟨m, ⟨n, c⟩, l, _, h, g⟩ := k
  exact ⟨⟨by rw [h]; exact f, g, r⟩, hp, by rw [h]; exact t, .inr ⟨i, n, hd, l, c, by rw [g.txns]; exact ht i l⟩⟩
theorem unlink_fill (z : Slot) (a : World) (x : Store) : unlinkFile (slotPlace z) (z.fill a x) = .ok (z.erased (z.fill a x)) := by
  cases z <;> simp only [slotPlace, unlinkFile, Slot.fill, Host.put_same, Option.isSome_some, ite_true] <;> rfl

section
variable {q : Prop} {C : Crypto} {d : Nat} {y : Yield} {s : St} {w : World} {z : Slot} {role : Role} {seed : Bytes}
  {label ca cb : Nat} {o : Option Host.Opening} {depth starts cap : Nat} {L : PyBC.Env Obj} {cur : Option V}

theorem unlink_marked (z : Slot) (a : World) (x : Store) (m : Nat × Nat) :
    unlinkFile (slotPlace z) (z.marked (z.fill a x) m) = .ok (z.erased (z.marked (z.fill a x) m)) := by
  cases z <;> simp only [slotPlace, unlinkFile, Slot.fill, Slot.marked, Host.put_same, Option.isSome_some, ite_true] <;> rfl
theorem markOf_fill (z : Slot) (a : World) (x : Store) : markOf z (z.fill a x) = markOf z a := by cases z <;> rfl

set_option hygiene false in
/-- One of the two settings of the new connection. -/
macro "pragma" e2:ident s2:ident k2:ident q2:ident u2:ident ":" s1:ident k1:ident q1:ident u1:ident : tactic => `(tactic| (
  obtain ⟨n1, c1⟩ := Linked.conn $k1
  ev [Linked.mode $k1, c1]
  clear n1 c1
  disk $e2 he
  rotate_left
  · ev []
    exact Ends.refused he $q1 $u1 (show (St.toSnap $s1).mode = .live from Linked.mode $k1) (isExc _ _) (fun nq => .bind_raised (may_refused nq))
      (by exact Linked.half (Linked.setEnv $k1 $e2) f rfl there hp hd ht)
  · ev []
    refine Ends.lost he $q1 $u1 rfl (fun nq => .bind_died (may_lost nq)) ?_
    show Files (undone (St.toSnap $s1).txns (St.toSnap $s1).world) _
    rw [Grow.txns (Linked.grow $k1), Linked.world $k1]
    exact f.undone
  have $q2 : q → Quiet (St.alloc (St.setEnv $s1 $e2) (.cursor [] (.obj (.neg 0)))).env := he.next $q1
  have $u2 : supply (St.alloc (St.setEnv $s1 $e2) (.cursor [] (.obj (.neg 0)))).env = supply s.env := he.supply.trans $u1
  have $k2 := Linked.alloc (Linked.setEnv $k1 $e2) (.cursor [] (.obj (.neg 0)))
  clear he $q1 $u1 $k1
  generalize (St.alloc (St.setEnv $s1 $e2) (.cursor [] (.obj (.neg 0)))) = $s2:ident at *))

set_option maxRecDepth 4000 in
/-- **`provision` behind the creation of the file.** -/
theorem provision_rest (P : Provided L z role seed label ca cb o depth starts cap) (h : s.mode = .live) (hq : q → Quiet s.env)
    (f : Files s.world w) (hs : seed.length = 2272) (al : Allotted label depth starts cap)
    (hz : storeIn s.world (New.part z) = none) (there : unlinkFile (slotPlace z) s.world = .ok (z.erased s.world))
    (hf : q → ca < 9223372036854775808 ∧ cb < 9223372036854775808) (free : q → markOf z s.world = none)
    (ho : ∀ x, o = some x → x.old < 18446744073709551616 ∧ x.left = 8)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none) :
    Done (EndsL q s.txns (cleanup (do
        mayRefuse
        let identity ← transaction (New.part z) (seedRows z role seed label ca cb o depth starts cap)
        let _ ← Host.New.anchor z identity
        pure ()) (do
        let _ ← Host.New.remove z
        pure ())) w (supply s.env)
      (fun _ fl _ s' w' => fl = .go ∧ Beside z s w s' w' ∧
        ∃ i, 0 < i ∧ w' = z.marked (z.fill w (Host.madeStore role seed label ca cb o depth starts cap i)) (i, 0))
      (fun _ s' w' => Beside z s w s' w'))
      (evalSs (prims C (call C (d + 1)) .provision y) 40 provision_sc (dropS 10 provision_body) cur L s) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩ := P
  simp only [provision_body, dropS]
  ev [h, p1, slotV]
  rw [last_stmt]
  refine try_cleanup_else (K := fun _ fl L2 s' w' => fl = .go ∧ (∃ i m, L2 n!"db" = some (.obj (.ref i)) ∧ s.next ≤ i ∧
        s'.cell i = some (.conn (New.part z) true m) ∧ s'.txns.lookup i = none) ∧ Beside z s w s' w' ∧
        ∃ i, 0 < i ∧ w' = z.marked (z.fill w (Host.madeStore role seed label ca cb o depth starts cap i)) (i, 0))
    (K' := fun _ fl _ s' w' => fl = .go ∧ Beside z s w s' w' ∧
        ∃ i, 0 < i ∧ w' = z.marked (z.fill w (Host.madeStore role seed label ca cb o depth starts cap i)) (i, 0))
    (E := Halfway z s w) (E' := fun _ s' w' => Beside z s w s' w') ?_ ?_ ?_ ?_
  · -- the body
    have hz0 : (L.set n!"db" (some (.lit .none))) n!"path" = some (slotV z) := by simp only [env_set]; exact p1
    disk e1 he
    rotate_left
    · ev []
      exact Ends.refused he hq rfl h (isExc _ _) (fun nq => .bind_raised (may_refused nq))
        ⟨⟨f, .setEnv (.refl _ _) e1, rfl⟩, hz0, there, .inl rfl⟩
    · ev []
      exact Ends.lost he hq rfl rfl (fun nq => .bind_died (may_lost nq)) f.undone
    have q1 : q → Quiet ((s.setEnv e1).alloc (.conn (New.part z) true 0)).env := he.next hq
    have u1 : supply ((s.setEnv e1).alloc (.conn (New.part z) true 0)).env = supply s.env := he.supply
    clear he
    have k1 : Linked z s.next s s.world ((s.setEnv e1).alloc (.conn (New.part z) true 0)) :=
      ⟨h, ⟨0, cell_new _ _⟩, Nat.le_refl _, Nat.lt_succ_self _, rfl, ((Grow.refl _ _).setEnv e1).alloc _⟩
    generalize (s.setEnv e1).alloc (.conn (New.part z) true 0) = s1 at *
    have hp : ((L.set n!"db" (some (.lit .none))).set n!"db" (some (.obj (.ref s.next)))) n!"path" = some (slotV z) := by
      simp only [env_set]; exact p1
    have hd : ((L.set n!"db" (some (.lit .none))).set n!"db" (some (.obj (.ref s.next)))) n!"db" = some (.obj (.ref s.next)) := rfl
    pragma e2 s2 k2 q2 u2 : s1 k1 q1 u1
    pragma e3 s3 k3 q3 u3 : s2 k2 q2 u2
    refine Done.stepL runs_may ?_
    obtain ⟨n3, c3⟩ := k3.conn
    have t3 := k3.grow.txns
    have w3 := k3.world
    ev [k3.mode, c3]
    generalize hL : (L.set n!"db" (some (.lit .none))).set n!"db" (some (.obj (.ref s.next))) = L1 at *
    have P1 : Params L1 s.next z role seed label ca cb o depth starts cap := by
      subst hL; constructor <;> (simp only [env_set]; first | assumption | rfl)
    rw [← t3, ← u3]
    lpiece with_txn (p := New.part z) (i := s.next) (n := n3)
      (K := fun x fl L2 s2 w2 => fl = .go ∧ 0 < x ∧ L2 n!"identity" = some (namedV x) ∧ Agree [n!"masks", n!"i", n!"offset", n!"identity", n!"phase"] L1 L2 ∧
        Linked z s.next s (z.fill s.world (Host.madeStore role seed label ca cb o depth starts cap x)) s2 ∧
        w2 = z.fill w (Host.madeStore role seed label ca cb o depth starts cap x))
      (KB := fun x fl L2 s2 w2 => fl = .go ∧ 0 < x ∧ L2 n!"identity" = some (namedV x) ∧ Agree [n!"masks", n!"i", n!"offset", n!"identity", n!"phase"] L1 L2 ∧
        Seed z s.next ((s.next, New.part z, s3.world) :: s3.txns) s3.world s (z.fill s3.world (Host.madeStore role seed label ca cb o depth starts cap x)) s2 ∧
        w2 = z.fill w (Host.madeStore role seed label ca cb o depth starts cap x))
      (E := Halfway z s w) (EB := fun L2 s2 w2 => SameNames L1 L2 ∧ Torn z s.next ((s.next, New.part z, s3.world) :: s3.txns) s3.world w s s2 w2)
      k3.mode q3 (by rw [w3]; exact f) c3 (by rw [t3]; exact ht _ (Nat.le_refl _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · ev [k3.mode, hd, c3]
    · -- the body
      intro e he hqe
      exact provision_seeds P1 (by rw [w3]; exact f) hqe hs (by rw [w3]; exact hz) (Linked.begin (w3 ▸ k3) e) al.word hf ho he seedRows_body
    · rintro x fl L2 s2 w2 ⟨_, _, _, _, S, rfl⟩
      exact ⟨by rw [S.world, w3]; exact f.fill z _, S.txns⟩
    · exact fun _ _ _ x => x.2.txns
    · rintro x fl L2 s2 w2 e ⟨g, xp, i2, ag, S, rfl⟩
      rw [S.world, w3]
      exact ⟨g, xp, i2, ag, .over S.mode S.conn S.grow S.low S.next t3 e _, rfl⟩
    · exact fun e => (k3.setEnv e).half f rfl there hp hd ht
    · rintro x fl L2 s2 w2 e ⟨g, xp, i2, ag, S, rfl⟩
      rw [S.world, w3]
      exact Linked.half (.over S.mode S.conn S.grow S.low S.next t3 e _) (f.fill z _) (wiped_fill ..) (unlink_fill ..)
        ((ag _ (by decide)).trans hp) ((ag _ (by decide)).trans hd) ht
    · rintro x fl L2 s2 w2 e ⟨g, xp, i2, ag, S, rfl⟩
      rw [S.world, S.back, w3, z.restore_fill]
      exact Linked.half (.over S.mode S.conn S.grow S.low S.next t3 e _) f rfl there
        ((ag _ (by decide)).trans hp) ((ag _ (by decide)).trans hd) ht
    · rintro L2 s2 w2 ⟨hl, S⟩
      rw [S.left, S.right, w3]
      obtain ⟨n, c⟩ := S.conn
      exact ⟨⟨f, ⟨S.grow.next, S.grow.cells, t3, S.grow.out, S.grow.saves⟩, rfl⟩, hl.path.trans hp, there, .inr ⟨s.next, n, hl.db.trans hd,
        Nat.le_refl _, c, by show List.lookup _ s3.txns = none; rw [t3]; exact ht _ (Nat.le_refl _)⟩⟩
    · -- the anchor
      rintro x fl L2 s4 w4 m4 q4 ⟨rfl, xp, i2, ag, k4, rfl⟩
      have l9 : L2 n!"anchor" = some (slotAnchorV z) := (ag _ (by decide)).trans P1.anchor
      have l17 : L2 n!"stream" = some (boolV true) := (ag _ (by decide)).trans P1.stream
      ev [m4, l9, l17, i2, slotAnchorV]
      have w4 := k4.world
      obtain ⟨n4, c4⟩ := k4.conn
      have t4 := k4.grow.txns
      have b4 : Beside z s w s4 (z.fill w (Host.madeStore role seed label ca cb o depth starts cap x)) :=
        ⟨by rw [w4]; exact f.fill z _, k4.grow, wiped_fill ..⟩
      have tx : s4.txns = s3.txns := t4.trans t3.symm
      partL (anchored_new (z := z) x m4 q4 b4.files (fun y => by rw [w4, markOf_fill]; exact free y))
      · rintro _ s5 _ w5 m5 q5 ⟨rfl, rfl, e, rfl⟩ _
        ev []
        refine Ends.returns m5 q5 (.pure _) ⟨rfl, ⟨s.next, n4, (ag _ (by decide)).trans hd, Nat.le_refl _, c4, ?_⟩, ⟨?_, ?_, ?_⟩, x, xp, rfl⟩
        · show List.lookup _ s4.txns = none
          rw [t4]; exact ht _ (Nat.le_refl _)
        · exact b4.files.marked z _
        · exact ⟨k4.grow.next, k4.grow.cells, k4.grow.txns, k4.grow.out, k4.grow.saves⟩
        · exact (wiped_marked ..).trans (wiped_fill ..)
      · rintro ⟨h1, h2⟩
        have b5 := b4.trans h1.beside
        obtain ⟨e, y5, rfl⟩ := h1.state
        refine ⟨b5, (ag _ (by decide)).trans hp, ?_, .inr ⟨s.next, n4, (ag _ (by decide)).trans hd, Nat.le_refl _, c4, ?_⟩⟩
        · rw [w4] at h2
          rcases h2 with h2 | ⟨m, h2⟩ <;> rw [h2]
          · exact unlink_fill ..
          · exact unlink_marked ..
        · show List.lookup _ s4.txns = none
          rw [t4]; exact ht _ (Nat.le_refl _)
  · -- the handler
    intro v L2 s2 w2 h2 q2 ⟨x, xs, hv, hu⟩ ⟨b0, p2, t2, db⟩
    subst hv
    have f2 := b0.files
    have g2 := b0.grow
    rcases db with d0 | ⟨i, m, d0, li, ci, lk⟩
    · ev [h2, hu, d0, p2, slotV]
      simp only [tr]
      have tx : s2.txns = s.txns := g2.txns
      partL (removed h2 q2 f2 t2)
      · intro _ s3 _ w3 h3 q3 ⟨hv, k⟩ _
        subst hv
        ev []
        exact Ends.raises h3 q3 ⟨x, xs, rfl, hu⟩ .raise (b0.trans k.beside)
      · exact fun k => b0.trans k.beside
    · ev [h2, hu, d0, p2, slotV, ci, lk]
      simp only [tr]
      have b1 := b0.setCell (.conn (New.part z) false m) li
      have tx : (s2.setCell i (.conn (New.part z) false m)).txns = s.txns := g2.txns
      partL (removed (s := s2.setCell i (.conn (New.part z) false m)) h2 q2 f2 t2)
      · intro _ s3 _ w3 h3 q3 ⟨hv, k⟩ _
        subst hv
        ev []
        exact Ends.raises h3 q3 ⟨x, xs, rfl, hu⟩ .raise (b1.trans k.beside)
      · exact fun k => b1.trans k.beside
  · -- `else: db.close()`
    intro x fl L2 s2 w2 h2 ⟨hf, ⟨i, m, d0, li, ci, lk⟩, b2, k⟩
    ev [h2, d0, ci, lk]
    exact ⟨hf, _, _, rfl, h2, rfl, b2.setCell _ li, k⟩
  · intro v L2 s2 h2
    ev [h2]
    exact ⟨_, _, rfl⟩
end

theorem fill_begun (z : Slot) (w : World) (x : Store) : z.fill (z.begun w) x = z.fill w x := by
  cases z <;> simp [Slot.fill, Slot.begun]
theorem markOf_begun (z : Slot) (a : World) : markOf z (z.begun a) = markOf z a := by cases z <;> rfl
theorem unlink_begun (z : Slot) (a : World) : unlinkFile (slotPlace z) (z.begun a) = .ok (z.erased (z.begun a)) := by
  cases z <;> simp only [slotPlace, unlinkFile, Slot.begun, Host.put_same, Option.isSome_some, ite_true] <;> rfl

/-- **`provision`.** `al`, `free`: what Python tests, or SQLite checks, and the translation leaves to the surroundings; a condition
under `q` only. After a value the seed has the length of the profile, the numbers are allotted and the two files hold the new
store and its mark. -/
theorem raw_provision (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (z : Slot) (role : Role)
    (seed : Bytes) (label ca cb : Nat) (o : Option Host.Opening) (depth starts cap : Nat) (h : s.mode = .live) (hq : q → Quiet s.env)
    (f : Files s.world w) (al : q → Allotted label depth starts cap ∧ ca < 9223372036854775808 ∧ cb < 9223372036854775808)
    (free : q → markOf z s.world = none) (ho : ∀ x, o = some x → x.old < 18446744073709551616 ∧ x.left = 8)
    (ht : ∀ j, s.next ≤ j → s.txns.lookup j = none) :
    Ends q s.txns (Host.provision z role seed label ca cb o depth starts cap) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Beside z s w s' w' ∧ seed.length = 2272 ∧ Allotted label depth starts cap ∧
        ∃ i, 0 < i ∧ w' = z.marked (z.fill w (Host.madeStore role seed label ca cb o depth starts cap i)) (i, 0)) (Beside z s w)
      (call C (d + 2) .provision none y [slotV z, roleV role, bytesV seed, direction, .obj .pilot6, labelV label, nat ca, nat cb,
        slotAnchorV z, boolV true, boolV false, openingV o, nat depth, boolV true, nat starts, nat cap, boolV true, boolV true] [] s) := by
  refine of_tree provision_same C (d + 1) .provision none rfl y _ _ s provision_sc
    [n!"path", n!"role", n!"seed", n!"direction", n!"profile", n!"session", n!"max_checks", n!"max_answers", n!"anchor", n!"strict", n!"status", n!"opening", n!"depth", n!"whole_batches", n!"rotation_starts", n!"session_cap", n!"stream", n!"managed"] false 40 rfl rfl (by rfl) rfl rfl rfl ?_
  unfold provision_src Src.eval
  dsimp only
  generalize hL : bindAll _ _ = L
  have P : Provided L z role seed label ca cb o depth starts cap := by subst hL; constructor <;> rfl
  clear hL
  rw [evalSs_split _ _ _ _ 8]
  obtain ⟨r, hr, k⟩ := provision_tests P h none
  rw [hr, provision_folded]
  rcases k with ⟨hs, al1, s1, rfl, m1, v1, x1, g1⟩ | ⟨bad, s1, m, rfl, m1, v1, x1, g1⟩
  rotate_left
  · ev []
    rw [← v1]
    by_cases hs : seed.length = 2272
    · exact Ends.raises m1 (by rw [v1]; exact hq) (isExc _ _) (.bind_raised (may_refused fun x => bad ⟨hs, (al x).1⟩)) ⟨by rw [x1]; exact f, g1, rfl⟩
    · refine Ends.raises m1 (by rw [v1]; exact hq) (isExc _ _) (.bind runs_may ?_) ⟨by rw [x1]; exact f, g1, rfl⟩
      rw [ite_eq_left hs]
      exact .bind_raised .raise
  refine Done.step runs_may ?_
  rw [ite_eq_right (not_not_intro hs)]
  iterate 6 refine Done.step runs_may ?_
  rw [← v1]
  have f1 : Files s1.world w := by rw [x1]; exact f
  have q1 : q → Quiet s1.env := by rw [v1]; exact hq
  have p1 := P.path
  rw [show ∀ (g : Flow Obj → PyBC.Env Obj → St → RS (Flow Obj)), thenS (some (.ok .go, L, s1)) g = g .go L s1 from fun _ => rfl]
  dsimp only [next]
  rw [evalSs_split _ _ _ _ 2, show dropS 2 (dropS 8 provision_body) = dropS 10 provision_body from rfl]
  generalize hR : dropS 10 provision_body = R
  simp only [provision_body, dropS, takeS]
  ev [m1, p1, slotV]
  rw [with_one]
  ev [m1]
  have tx : s1.txns = s.txns := g1.txns
  partL (created (z := z) m1 q1 f1)
  · rintro _ s2 _ w2 m2 q2 ⟨rfl, free0, rfl, e, rfl⟩
    ev [m2]
    subst hR
    have P2 : Provided (L.set n!"path" (some (.obj (.path (slotPlace z))))) z role seed label ca cb o depth starts cap := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := P
      constructor <;> (simp only [env_set]; first | assumption | rfl)
    have b2 : Beside z s w ((s1.setEnv e).setWorld (z.begun s1.world)) (z.begun w) :=
      ⟨f1.begun z, ⟨g1.next, g1.cells, g1.txns, g1.out, g1.saves⟩, wiped_begun z w⟩
    have rest := provision_rest (cur := none) (C := C) (d := d) (y := y) P2 m2 q2 b2.files hs al1
      (storeIn_begun z _ (taken_store (by rw [taken_eq f1]; exact free0))) (unlink_begun z _) (fun x => (al x).2)
      (fun x => (markOf_begun z _).trans (by rw [x1]; exact free x)) ho
      (fun j hj => (congrArg _ g1.txns).trans (ht j (Nat.le_trans g1.next hj)))
    rw [show ((s1.setEnv e).setWorld (z.begun s1.world)).txns = s.txns from g1.txns] at rest
    refine Done.congr (hm_bind_pure _).symm (Done.seq (F := fun r => wrap false _ r) rest ?_ ?_ ?_)
    · rintro _ _ L3 s3 w3 m3 q3 ⟨rfl, b3, i, ip, rfl⟩
      ev [m3]
      exact Ends.returns m3 q3 (.pure _) ⟨rfl, b2.trans b3, hs, al1, i, ip, by rw [fill_begun]⟩
    · intro v L3 s3 w3 m3 q3 hv b3
      exact ⟨_, rfl, hv, b2.trans b3⟩
    · intro v L3 s3 m3
      exact ⟨_, rfl⟩
  · exact fun k => ⟨k.files, g1.trans k.beside.grow, k.rest⟩
end BCRun
