/-
The compiler puts code in front of its continuation, and how much does not depend on handlers,
depths, labels or the continuation.
-/
import PyBC.Compile
set_option autoImplicit false
namespace PyBC

/-- `f` puts a fixed number of instructions in front of the continuation. -/
def Pre {A : Type} (f : A → Cd → Cd) : Prop :=
  ∃ m, ∀ a k, ∃ p : Cd, p.length = m ∧ f a k = p ++ k

variable {A B : Type}

theorem Pre.id : Pre (fun (_ : A) k => k) := ⟨0, fun _ _ => ⟨[], rfl, rfl⟩⟩

theorem Pre.cons {f : A → Cd → Cd} (i : A → Cd → Ins) (h : Pre f) :
    Pre (fun a k => i a k :: f a k) := by
  obtain ⟨m, h⟩ := h
  refine ⟨m + 1, fun a k => ?_⟩
  obtain ⟨p, h1, h2⟩ := h a k
  exact ⟨i a k :: p, by simp [h1], by simp [h2]⟩

theorem Pre.comp {f : A → Cd → Cd} {g : B → Cd → Cd} (t : A → Cd → B) (hg : Pre g) (hf : Pre f) :
    Pre (fun a k => g (t a k) (f a k)) := by
  obtain ⟨m, hg⟩ := hg
  obtain ⟨n, hf⟩ := hf
  refine ⟨m + n, fun a k => ?_⟩
  obtain ⟨p, h1, h2⟩ := hf a k
  obtain ⟨q, h3, h4⟩ := hg (t a k) (f a k)
  exact ⟨q ++ p, by simp [h1, h3], by simp only [h4]; rw [h2, List.append_assoc]⟩

theorem Pre.of {f : A → Cd → Cd} {g : B → Cd → Cd} (t : A → B) (hg : Pre g)
    (h : ∀ a k, f a k = g (t a) k) : Pre f := by
  obtain ⟨m, hg⟩ := hg
  exact ⟨m, fun a k => by rw [h]; exact hg (t a) k⟩

theorem Pre.suffix {f : A → Cd → Cd} (h : Pre f) (a : A) (k : Cd) : k <:+ f a k := by
  obtain ⟨m, h⟩ := h
  obtain ⟨p, _, h2⟩ := h a k
  exact ⟨p, h2.symm⟩

theorem Pre.length {f : A → Cd → Cd} (h : Pre f) (a b : A) {k k' : Cd}
    (hk : k.length = k'.length) : (f a k).length = (f b k').length := by
  obtain ⟨m, h⟩ := h
  obtain ⟨p, h1, h2⟩ := h a k
  obtain ⟨q, h3, h4⟩ := h b k'
  simp [h2, h4, h1, h3, hk]

/-- A context for `CoV`: handler and depth. -/
abbrev PV (f : CoV) : Prop := Pre (fun (a : Option Hd × Nat) k => f a.1 a.2 k)
/-- With a label. -/
abbrev PL (f : Nat → CoV) : Prop := Pre (fun (a : Nat × Option Hd × Nat) k => f a.1 a.2.1 a.2.2 k)

theorem PV.at {f : CoV} (hf : PV f) {g : A → Cd → Cd} (h : A → Cd → Option Hd) (d : A → Cd → Nat)
    (hg : Pre g) : Pre (fun a k => f (h a k) (d a k) (g a k)) :=
  Pre.comp (fun a k => (h a k, d a k)) hf hg

theorem PL.at {f : Nat → CoV} (hf : PL f) {g : A → Cd → Cd} (l : A → Cd → Nat)
    (h : A → Cd → Option Hd) (d : A → Cd → Nat) (hg : Pre g) :
    Pre (fun a k => f (l a k) (h a k) (d a k) (g a k)) :=
  Pre.comp (fun a k => (l a k, h a k, d a k)) hf hg

structure CoE.Good (c : CoE) : Prop where
  val : PV c.val
  cond : ∀ b, PL (c.cond b)
  callee : PV c.callee

theorem spin_pre : Pre (fun (_ : A) k => spin k) := Pre.cons (fun _ k => jmp (k.length + 1)) .id

theorem CoE.Good.of {v : CoV} (h : PV v) : (CoE.of v).Good where
  val := h
  cond _ := h.at _ _ (.cons _ (.cons _ .id))
  callee := h.at _ _ (.cons _ .id)

theorem loadName_pre (sc : Scope) (x : Name) : PV (loadName sc x) := by
  unfold loadName; cases sc.kind x <;> exact .cons _ .id

theorem setName_pre (sc : Scope) (x : Name) : PV (setName sc x) := by
  unfold setName; cases sc.kind x
  · exact .cons _ .id
  · exact .cons _ .id
  · exact spin_pre

theorem testCmp_pre (o : CmpOp) {f : A → Cd → Cd} (h : A → Cd → Option Hd) (hf : Pre f) :
    Pre (fun a k => testCmp o (h a k) (f a k)) := by
  cases o <;> first | exact hf | exact .cons _ hf

theorem lastCmp_pre (o : CmpOp) (r : Expr) (c : Bool) {f : A → Cd → Cd} (l : A → Cd → Nat)
    (h : A → Cd → Option Hd) (hf : Pre f) :
    Pre (fun a k => lastCmp o r c (l a k) (h a k) (f a k)) := by
  unfold lastCmp; split
  · exact .cons _ (.cons _ hf)
  · exact .cons _ (testCmp_pre _ _ (.cons _ hf))

theorem Pre.ite {f g : A → Cd → Cd} (c : Prop) [Decidable c] (hf : Pre f) (hg : Pre g) :
    Pre (fun a k => if c then f a k else g a k) := by
  by_cases h : c
  · simpa only [h, ite_true] using hf
  · simpa only [h, ite_false] using hg

theorem foldr_pre {f : A → Cd → Cd} (i : A → Cd → Name → Ins) (xs : List Name) (hf : Pre f) :
    Pre (fun a k => xs.foldr (fun x k' => i a k x :: k') (f a k)) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih => exact .cons (fun a k => i a k x) ih

theorem cFun_pre (id : Nat) (xs : List Name) {f : A → Cd → Cd} (h : A → Cd → Option Hd)
    (hf : Pre f) : Pre (fun a k => cFun id xs (h a k) (f a k)) := by
  unfold cFun
  refine .ite _ (.cons _ (.cons _ hf)) ?_
  exact foldr_pre (fun a k x => li (h a k) .fastChk x) xs (.cons _ (.cons _ (.cons _ (.cons _ hf))))

theorem saves_pre (xs : List Name) {f : A → Cd → Cd} (h : A → Cd → Option Hd) (hf : Pre f) :
    Pre (fun a k => saves (h a k) xs (f a k)) := foldr_pre (fun a k x => li (h a k) .clear x) xs hf

theorem restores_pre (xs : List Name) {f : A → Cd → Cd} (h : A → Cd → Option Hd) (hf : Pre f) :
    Pre (fun a k => restores (h a k) xs (f a k)) := foldr_pre (fun a k x => li (h a k) .set x) xs hf

theorem compCode_pre (kd : CompKind) (xs : List Name) {first loops : CoV}
    {out : Option Hd → Cd → Cd} (h1 : PV first) (h2 : PV loops) (h3 : Pre out) :
    PV (compCode kd xs first loops out) := by
  unfold compCode
  refine h1.at _ _ (saves_pre _ _ (.cons _ (.cons _ (.cons _ (h2.at _ _ ?_)))))
  refine Pre.comp (g := out) (fun (a : Option Hd × Nat) _ => a.1) h3 (.cons _ ?_)
  exact .cons _ (.cons _ (.cons _ (restores_pre _ _ (.cons _ .id))))

theorem compOut_pre (xs : List Name) : Pre (compOut xs) :=
  .cons _ (restores_pre _ _ .id)

theorem compOutTo_pre (t : Name) (xs : List Name) : Pre (compOutTo t xs) :=
  .cons _ (restores_pre _ _ .id)

/-- A loop: the body may use the label of its own head. -/
theorem fixHead_pre {f : Nat → A → Cd → Cd} (h : Pre (fun (a : Nat × A) k => f a.1 a.2 k)) :
    Pre (fun a k => fixHead fun l => f l a k) :=
  Pre.comp (g := fun (a : Nat × A) k => f a.1 a.2 k) (fun a k => ((f 0 a k).length, a)) h .id

/-- The label that the body of a loop gets is the one of its head. -/
theorem fixHead_length {f : Nat → A → Cd → Cd} (h : Pre (fun (a : Nat × A) k => f a.1 a.2 k))
    (a : A) (k : Cd) : (f (f 0 a k).length a k).length = (f 0 a k).length :=
  h.length (_, a) (0, a) rfl

theorem starArg_pre (sc : Scope) (args : Exprs) {f : A → Cd → Cd} (h : A → Cd → Option Hd)
    (d : A → Cd → Nat) (hf : Pre f) (h1 : PV (cStar sc args 0))
    (h2 : ∀ e, args = .cons (.starred e) .nil → PV (cE sc e).val) :
    Pre (fun a k => match args with
      | .cons (.starred e) .nil => (cE sc e).val (h a k) (d a k) (f a k)
      | args => cStar sc args 0 (h a k) (d a k) (pi (h a k) (.op .listToTuple 1) :: f a k)) := by
  split
  · exact (h2 _ rfl).at _ _ hf
  · exact h1.at _ _ (.cons _ hf)

mutual
theorem cE_pre : ∀ (e : Expr) (sc : Scope), (cE sc e).Good
  | .const _, _ => .of (.cons _ .id)
  | .name x, sc => .of (loadName_pre sc x)
  | .attr e a, sc => by
    rw [cE]
    refine ⟨(cE_pre e sc).val.at _ _ (.cons _ .id),
      fun _ => (cE_pre e sc).val.at _ _ (.cons _ (.cons _ (.cons _ .id))), ?_⟩
    · exact (cE_pre e sc).val.at _ _ (.ite _ (.cons _ (.cons _ .id)) (.cons _ .id))
  | .subscript e i, sc => by
    have he := cE_pre e sc
    have hi := cE_pre i sc
    have hs := slice_pre i sc
    by_cases h : ∃ lo hi, i = .slice lo hi
    · obtain ⟨lo, hi, rfl⟩ := h
      rw [cE]
      exact .of (he.val.at _ _ ((hs _ _ rfl).1.val.at _ _ ((hs _ _ rfl).2.val.at _ _
        (.cons _ .id))))
    · rw [cE]
      · exact .of (he.val.at _ _ (hi.val.at _ _ (.cons _ .id)))
      · exact fun lo hi e => h ⟨lo, hi, e⟩
  | .slice _ _, _ => .of spin_pre
  | .binop o l r, sc => by
    rw [cE]; refine .of ?_
    split
    · exact .cons _ .id
    · exact (cE_pre l sc).val.at _ _ ((cE_pre r sc).val.at _ _ (.cons _ .id))
  | .not e, sc => by
    rw [cE]
    exact ⟨(cE_pre e sc).val.at _ _ (.cons _ (.cons _ .id)), fun b => (cE_pre e sc).cond _,
      spin_pre⟩
  | .boolop isOr es, sc => by
    rw [cE]; exact ⟨cBool_pre es sc isOr, fun b => cBoolC_pre es sc isOr b, spin_pre⟩
  | .compare l ops rs, sc => by
    rw [cE]
    refine ⟨.ite _ spin_pre ((cE_pre l sc).val.at _ _ (.ite _ ?_ ?_)),
      fun b => .ite _ spin_pre ((cE_pre l sc).val.at _ _ (.ite _ ?_ ?_)), spin_pre⟩
    · exact (cCmp_pre rs sc ops).at _ _ _ .id
    · exact (cCmp_pre rs sc ops).at _ _ _ (.cons _ (.cons _ (.cons _ .id)))
    · exact Pre.comp (fun (a : Nat × Option Hd × Nat) _ => (a.1, 0, a.2.1, a.2.2))
        (cCmpC_pre rs sc ops b) .id
    · refine Pre.comp (fun (a : Nat × Option Hd × Nat) k => (a.1, _, a.2.1, a.2.2))
        (cCmpC_pre rs sc ops b) (.cons _ (.cons _ ?_))
      cases b
      · exact .cons _ .id
      · exact .id
  | .call f args kws kvs, sc => by
    rw [cE]; refine .of (.ite _ spin_pre (.ite _ ?_ ?_))
    · refine (cE_pre f sc).val.at _ _ (.cons _ (starArg_pre sc args _ _ ?_ (cStar_pre args sc 0) ?_))
      · exact .ite _ (.cons _ .id) (.ite _
          (.cons _ ((cEs_pre kvs sc).at _ _ (.cons _ (.cons _ .id))))
          ((cEs_pre kvs sc).at _ _ (.cons _ (.cons _ (.cons _ .id)))))
      · exact starOne_pre args sc
    · exact (cE_pre f sc).callee.at _ _ ((cEs_pre args sc).at _ _ (.ite _ (.cons _ .id)
        ((cEs_pre kvs sc).at _ _ (.cons _ (.cons _ .id)))))
  | .ifExp c a b, sc => by
    rw [cE]
    exact ⟨((cE_pre c sc).cond false).at _ _ _ ((cE_pre a sc).val.at _ _ (.cons _
        ((cE_pre b sc).val.at _ _ .id))),
      fun x => ((cE_pre c sc).cond false).at _ _ _ (((cE_pre a sc).cond x).at _ _ _ (.cons _
        (((cE_pre b sc).cond x).at _ _ _ .id))), spin_pre⟩
  | .tuple es, sc => by
    rw [cE]; refine .of (.ite _ ((cStar_pre es sc 0).at _ _ (.cons _ .id)) ?_)
    split
    · exact .cons _ .id
    · exact (cEs_pre es sc).at _ _ (.cons _ .id)
  | .list es, sc => by
    rw [cE]; refine .of (.ite _ (cStar_pre es sc 0) ?_)
    split
    · exact .cons _ (.cons _ (.cons _ .id))
    · exact (cEs_pre es sc).at _ _ (.cons _ .id)
  | .set es, sc => by
    rw [cE]; exact .of (.ite _ spin_pre ((cEs_pre es sc).at _ _ (.cons _ .id)))
  | .dict kvs, sc => by
    rw [cE]; refine .of (.ite _ ?_ (.ite _ spin_pre (.cons _ (cAdd_pre kvs sc _ _))))
    split
    · exact (cVals_pre kvs sc).at _ _ (.cons _ (.cons _ .id))
    · exact (cEs_pre kvs sc).at _ _ (.cons _ .id)
  | .starred _, _ => .of spin_pre
  | .joined es, sc => by
    have he := cEs_pre es sc
    have h1 := single_pre es sc
    by_cases h : ∃ e, es = .cons e .nil
    · obtain ⟨e, rfl⟩ := h
      rw [cE]; exact .of (h1 _ rfl).val
    · rw [cE]
      · exact .of (he.at _ _ (.cons _ .id))
      · exact fun e x => h ⟨e, x⟩
  | .formatted e f, sc => by
    have he := cE_pre e sc
    have hf := cE_pre f sc
    by_cases h : f = .absent
    · subst h; rw [cE]; exact .of (he.val.at _ _ (.cons _ .id))
    · rw [cE]
      · exact .of (he.val.at _ _ (hf.val.at _ _ (.cons _ .id)))
      · exact h
  | .comp kd elt gens, sc => by
    rw [cE]
    by_cases h : gens.targets.isEmpty = true
    · rw [ite_eq_left h]; exact .of spin_pre
    rw [ite_eq_right h]
    exact .of (compCode_pre _ _ (cFirst_pre gens sc) (cGens_pre gens _ _ _ (fun i =>
      (cE_pre elt _).val.at _ _ (.cons _ .id))) (compOut_pre _))
  | .genexp id elt gens, sc => by
    rw [cE]; exact .of (cFun_pre _ _ _ ((cFirst_pre gens sc).at _ _ (.cons _ .id)))
  | .yield e, sc => by rw [cE]; exact .of ((cE_pre e sc).val.at _ _ (.cons _ .id))
  | .absent, _ => .of (.cons _ .id)

theorem slice_pre : ∀ (i : Expr) (sc : Scope) (lo hi : Expr), i = .slice lo hi →
    (cE sc lo).Good ∧ (cE sc hi).Good
  | .slice lo hi, sc, _, _, rfl => ⟨cE_pre lo sc, cE_pre hi sc⟩

theorem single_pre : ∀ (es : Exprs) (sc : Scope) (e : Expr), es = .cons e .nil → (cE sc e).Good
  | .cons e .nil, sc, _, rfl => cE_pre e sc

theorem star_pre : ∀ (e : Expr) (sc : Scope) (e' : Expr), e = .starred e' → (cE sc e').Good
  | .starred e, sc, _, rfl => cE_pre e sc

theorem starOne_pre : ∀ (es : Exprs) (sc : Scope) (e : Expr), es = .cons (.starred e) .nil →
    PV (cE sc e).val
  | .cons (.starred e) .nil, sc, _, rfl => (cE_pre e sc).val

theorem cBool_pre : ∀ (es : Exprs) (sc : Scope) (isOr : Bool), PV (cBool sc isOr es)
  | .nil, _, _ => spin_pre
  | .cons e .nil, sc, isOr => by rw [cBool]; exact (cE_pre e sc).val
  | .cons e (.cons e2 es), sc, isOr => by
    rw [cBool]
    · exact (cE_pre e sc).val.at _ _ (.cons _ (.cons _ (.cons _ (.cons _
        (cBool_pre (.cons e2 es) sc isOr)))))
    · intro h; cases h

theorem cBoolC_pre : ∀ (es : Exprs) (sc : Scope) (isOr c : Bool), PL (cBoolC sc isOr es c)
  | .nil, _, _, _ => spin_pre
  | .cons e .nil, sc, isOr, c => by
    have h : cBoolC sc isOr (.cons e .nil) c = (cE sc e).cond c := funext fun l => by rw [cBoolC]
    rw [h]; exact (cE_pre e sc).cond c
  | .cons e (.cons e2 es), sc, isOr, c => by
    have h : cBoolC sc isOr (.cons e (.cons e2 es)) c = fun l h d k =>
        (cE sc e).cond isOr (if isOr = c then l else k.length) h d
          (cBoolC sc isOr (.cons e2 es) c l h d k) := funext fun l => by
      rw [cBoolC]; intro h; cases h
    rw [h]
    exact ((cE_pre e sc).cond isOr).at _ _ _ (cBoolC_pre (.cons e2 es) sc isOr c)

theorem cCmp_pre : ∀ (rs : Exprs) (sc : Scope) (ops : List CmpOp), PL (cCmp sc ops rs)
  | .nil, _, [] => spin_pre
  | .nil, _, [_] => spin_pre
  | .nil, _, _ :: _ :: _ => spin_pre
  | .cons _ _, _, [] => spin_pre
  | .cons r .nil, sc, [o] => by
    have h : cCmp sc [o] (.cons r .nil) = fun _ h d k =>
      (cE sc r).val h (d + 1) (pi h (cmpMic o) :: k) := funext fun l => by rw [cCmp]
    rw [h]
    exact (cE_pre r sc).val.at _ _ (.cons _ .id)
  | .cons r (.cons r2 rs), sc, [o] => by
    have ih := cCmp_pre (.cons r2 rs) sc []
    rw [show cCmp sc (o :: []) (.cons r (.cons r2 rs)) = fun lc h d k =>
        (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          pi h (.copy 0) :: pi h .toBool :: ji h (.pjump false) lc :: pi h .pop ::
          cCmp sc [] (.cons r2 rs) lc h d k) from funext fun l => by rw [cCmp]; intros; simp_all]
    exact (cE_pre r sc).val.at _ _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons _ ih)))))))
  | .cons r rs, sc, o :: o2 :: ops => by
    have ih := cCmp_pre rs sc (o2 :: ops)
    rw [show cCmp sc (o :: (o2 :: ops)) (.cons r rs) = fun lc h d k =>
        (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          pi h (.copy 0) :: pi h .toBool :: ji h (.pjump false) lc :: pi h .pop ::
          cCmp sc (o2 :: ops) rs lc h d k) from funext fun l => by rw [cCmp]; intros; simp_all]
    exact (cE_pre r sc).val.at _ _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons _ ih)))))))

theorem cCmpC_pre : ∀ (rs : Exprs) (sc : Scope) (ops : List CmpOp) (c : Bool),
    Pre (fun (a : Nat × Nat × Option Hd × Nat) k => cCmpC sc ops rs c a.1 a.2.1 a.2.2.1 a.2.2.2 k)
  | .nil, _, [], _ => spin_pre
  | .nil, _, [_], _ => spin_pre
  | .nil, _, _ :: _ :: _, _ => spin_pre
  | .cons _ _, _, [], _ => spin_pre
  | .cons r .nil, sc, [o], c => by
    rw [show cCmpC sc [o] (.cons r .nil) c = fun l _ h d k =>
      (cE sc r).val h (d + 1) (lastCmp o r c l h k) from
        funext fun l => funext fun lc => by rw [cCmpC]]
    exact (cE_pre r sc).val.at _ _ (lastCmp_pre _ _ _ _ _ .id)
  | .cons r (.cons r2 rs), sc, [o], c => by
    have ih := cCmpC_pre (.cons r2 rs) sc [] c
    rw [show cCmpC sc (o :: []) (.cons r (.cons r2 rs)) c = fun l lc h d k =>
        (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          testCmp o h (ji h (.pjump false) lc :: cCmpC sc [] (.cons r2 rs) c l lc h d k)) from
          funext fun l => funext fun lc => by rw [cCmpC]; intros; simp_all]
    exact (cE_pre r sc).val.at _ _ (.cons _ (.cons _ (.cons _ (testCmp_pre _ _ (.cons _ ih)))))
  | .cons r rs, sc, o :: o2 :: ops, c => by
    have ih := cCmpC_pre rs sc (o2 :: ops) c
    rw [show cCmpC sc (o :: (o2 :: ops)) (.cons r rs) c = fun l lc h d k =>
        (cE sc r).val h (d + 1) (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          testCmp o h (ji h (.pjump false) lc :: cCmpC sc (o2 :: ops) rs c l lc h d k)) from
          funext fun l => funext fun lc => by rw [cCmpC]; intros; simp_all]
    exact (cE_pre r sc).val.at _ _ (.cons _ (.cons _ (.cons _ (testCmp_pre _ _ (.cons _ ih)))))

theorem cEs_pre : ∀ (es : Exprs) (sc : Scope), PV (cEs sc es)
  | .nil, _ => .id
  | .cons e es, sc => by rw [cEs]; exact (cE_pre e sc).val.at _ _ ((cEs_pre es sc).at _ _ .id)

theorem cStar_pre : ∀ (es : Exprs) (sc : Scope) (n : Nat), PV (cStar sc es n)
  | .nil, _, _ => .cons _ .id
  | .cons e es, sc, n => by
    have he := cE_pre e sc
    have h1 := star_pre e sc
    by_cases h : ∃ e', e = .starred e'
    · obtain ⟨e', rfl⟩ := h
      rw [cStar]; exact .cons _ ((h1 _ rfl).val.at _ _ (.cons _ (cMore_pre es sc)))
    · rw [cStar]
      · exact he.val.at _ _ (cStar_pre es sc _)
      · exact fun e' x => h ⟨e', x⟩

theorem cMore_pre : ∀ (es : Exprs) (sc : Scope), PV (cMore sc es)
  | .nil, _ => .id
  | .cons e es, sc => by
    have he := cE_pre e sc
    have h1 := star_pre e sc
    by_cases h : ∃ e', e = .starred e'
    · obtain ⟨e', rfl⟩ := h
      rw [cMore]; exact (h1 _ rfl).val.at _ _ (.cons _ (cMore_pre es sc))
    · rw [cMore]
      · exact he.val.at _ _ (.cons _ (cMore_pre es sc))
      · exact fun e' x => h ⟨e', x⟩

theorem cVals_pre : ∀ (es : Exprs) (sc : Scope), PV (cVals sc es)
  | .nil, _ => .id
  | .cons _ .nil, _ => .id
  | .cons _ (.cons v kvs), sc => by
    rw [cVals]; exact (cE_pre v sc).val.at _ _ ((cVals_pre kvs sc).at _ _ .id)

theorem cAdd_pre : ∀ (es : Exprs) (sc : Scope) (m : Nat) (ks : List Const), PV (cAdd sc m ks es)
  | .nil, _, 0, _ => .cons _ (.cons _ (.cons _ .id))
  | .nil, _, _ + 1, _ => spin_pre
  | .cons a .nil, _, 0, _ => by cases a <;> exact spin_pre
  | .cons _ .nil, _, _ + 1, _ => spin_pre
  | .cons a (.cons v kvs), sc, m + 1, ks => by
    rw [cAdd]; exact (cE_pre a sc).val.at _ _ ((cE_pre v sc).val.at _ _ (.cons _
      (cAdd_pre kvs sc m ks)))
  | .cons a (.cons v kvs), sc, 0, ks => by
    have hv := cE_pre v sc
    by_cases h : ∃ c, a = .const c
    · obtain ⟨c, rfl⟩ := h
      rw [cAdd]; exact hv.val.at _ _ (cAdd_pre kvs sc 0 _)
    · cases a <;> first | exact spin_pre | exact absurd ⟨_, rfl⟩ h

theorem cFirst_pre : ∀ (g : Gens) (sc : Scope), PV (cFirst sc g)
  | .nil, _ => spin_pre
  | .cons _ it _ _, sc => by rw [cFirst]; exact (cE_pre it sc).val.at _ _ (.cons _ .id)

theorem cGens_pre : ∀ (g : Gens) (sc : Scope) (first : Bool) (i : Nat) {body : Nat → CoV},
    (∀ i, PV (body i)) → PV (cGens sc g first i body)
  | .nil, _, _, i, _, h => h i
  | .cons t it ifs rest, sc, first, i, body, hb => by
    have hl : Pre (fun (a : Option Hd × Nat) k => pi a.1 (.op .iter 1) :: fixHead fun l =>
        ji a.1 .forIter k.length :: cT sc t a.1 (a.2 + 1) (cIfs sc ifs l a.1 (a.2 + 1)
        (cGens sc rest false i body a.1 (a.2 + 1) (jmp l :: k)))) := by
      refine .cons _ (fixHead_pre (f := fun l (a : Option Hd × Nat) k => _) ?_)
      refine .cons _ ((cT_pre t sc).at _ _ ((cIfs_pre ifs sc).at _ _ _ ?_))
      exact (cGens_pre rest sc false i hb).at _ _ (.cons _ .id)
    rw [cGens]
    refine .ite _ hl ?_
    exact (cE_pre it sc).val.at _ _ (.cons _ hl)

theorem cIfs_pre : ∀ (es : Exprs) (sc : Scope), PL (cIfs sc es)
  | .nil, _ => .id
  | .cons e es, sc => by
    rw [show cIfs sc (.cons e es) = fun l h d k =>
      (cE sc e).cond false l h d (cIfs sc es l h d k) from funext fun l => by rw [cIfs]]
    exact ((cE_pre e sc).cond false).at _ _ _ (cIfs_pre es sc)

theorem cT_pre : ∀ (t : Expr) (sc : Scope), PV (cT sc t)
  | .name x, sc => setName_pre sc x
  | .attr e a, sc => by rw [cT]; exact (cE_pre e sc).val.at _ _ (.cons _ .id)
  | .subscript e i, sc => by
    have he := cE_pre e sc
    have hi := cE_pre i sc
    by_cases h : ∃ lo hi, i = .slice lo hi
    · obtain ⟨lo, hi, rfl⟩ := h
      exact spin_pre
    · rw [cT]
      · exact he.val.at _ _ (hi.val.at _ _ (.cons _ .id))
      · exact fun lo hi e => h ⟨lo, hi, e⟩
  | .tuple es, sc => by rw [cT]; exact .cons _ (cTs_pre es sc)
  | .starred e, sc => by rw [cT]; exact cT_pre e sc
  | .const _, _ => spin_pre
  | .slice _ _, _ => spin_pre
  | .binop _ _ _, _ => spin_pre
  | .not _, _ => spin_pre
  | .boolop _ _, _ => spin_pre
  | .compare _ _ _, _ => spin_pre
  | .call _ _ _ _, _ => spin_pre
  | .ifExp _ _ _, _ => spin_pre
  | .list _, _ => spin_pre
  | .set _, _ => spin_pre
  | .dict _, _ => spin_pre
  | .joined _, _ => spin_pre
  | .formatted _ _, _ => spin_pre
  | .comp _ _ _, _ => spin_pre
  | .genexp _ _ _, _ => spin_pre
  | .yield _, _ => spin_pre
  | .absent, _ => spin_pre

theorem cTs_pre : ∀ (ts : Exprs) (sc : Scope), PV (cTs sc ts)
  | .nil, _ => .id
  | .cons t ts, sc => by
    rw [cTs]
    exact .ite _ (.cons _ (cTs_pre ts sc)) ((cT_pre t sc).at _ _ (cTs_pre ts sc))
end
end PyBC
