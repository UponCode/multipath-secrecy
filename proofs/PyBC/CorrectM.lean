/-
Main induction for expressions, targets and comprehensions.
-/
import PyBC.CorrectL
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PyBC

variable {X S : Type}

section
variable (O : Ops X S) (C : Cd) (n : Nat)

/-- `cd` does what the body of a comprehension does, on stacks with property `P`. -/
def BodyOk (cur : Option (Val X)) (ev : SM X S (Flow X)) (cd : CoV) (P : List (Item X) → Prop) :
    Prop :=
  ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {s : S},
    cd h d k <:+ C → stk.length = d → HOk h d → P stk →
    SimM (cstep O C) n (ev L s) (.run (cd h d k) ⟨stk, L, cur, s⟩)
      (fun fl L s c' => fl = .go ∧ c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur)

end

variable {O : Ops X S} {C : Cd} {n : Nat} {h : Option Hd} {k : Cd} {stk : List (Item X)}
  {cur : Option (Val X)} {L : Env X} {s : S}

theorem ValOk.stop : ValOk O C n (fun _ _ => EM.stop) cSpin := fun hs _ _ => Sim.stop hs

theorem ValOk.const (c : Const) :
    ValOk O C n (fun _ _ => pure (constVal c)) (fun h _ k => pi h (.const c) :: k) :=
  fun _ _ _ => .pure ⟨1, rfl⟩

theorem ValOk.name (sc : Scope) (x : Name) : ValOk O C n (O.loadName sc x) (loadName sc x) :=
  fun _ _ _ => loadName_ok

theorem CalleeOk.stop : CalleeOk O C n (fun _ _ => EM.stop) cSpin := fun hs _ _ => Sim.stop hs

theorem Sim.eq {A : Type} {f : Cfg Cd X S → Cfg Cd X S} {m : Nat}
    {r r' : Option (Except (Val X) A × S)} {c : Cfg Cd X S}
    {ok : A → S → Cfg Cd X S} {er : Val X → S → Cfg Cd X S} (h : r = r') (hs : Sim f m r c ok er) :
    Sim f m r' c ok er := h ▸ hs

theorem cells_ok : ∀ (xs : List Name) (stk : List (Item X)) (s : S), HOk h stk.length →
    Sim (cstep O C) n (O.cells xs L cur s)
      (.run (xs.foldr (fun x k => li h .fastChk x :: k) k) ⟨stk, L, cur, s⟩)
      (fun vs s => .run k ⟨pushAll vs stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) ∧
    ∀ vs s', O.cells xs L cur s = some (.ok vs, s') → vs.length = xs.length
  | [], stk, s, _ => ⟨⟨0, rfl⟩, fun vs s' h => by cases h; rfl⟩
  | x :: xs, stk, s, hh => by
    have hc : ∀ s, Sim (cstep O C) n
        ((match L x with | some c => pure c | none => O.raise (.unbound x) [] cur : EM X S _) s)
        (.run (li h .fastChk x :: xs.foldr (fun x k => li h .fastChk x :: k) k) ⟨stk, L, cur, s⟩)
        (fun v s => .run (xs.foldr (fun x k => li h .fastChk x :: k) k) ⟨.val v :: stk, L, cur, s⟩)
        (fun e s => thr C h stk cur e L s) := by
      intro s
      cases hx : L x with
      | some c => exact ⟨1, by simp [steps, cstep, li, exec, lexec, hx, Act.cfg]⟩
      | none => exact fail_ok (by simp [cstep, li, exec, lexec, hx])
    constructor
    · refine Sim.bind (abs O C) (hc s) (fun _ _ => rfl) fun c s' _ => ?_
      refine Sim.bind (abs O C) (cells_ok xs (.val c :: stk) s' hh.succ).1 (fun _ _ => thr_cons hh) fun cs s'' _ => ?_
      exact ⟨0, rfl⟩
    · intro vs s' hv
      obtain ⟨c, s1, _, hv⟩ := EM.bind_inv hv
      obtain ⟨cs, s2, h2, hv⟩ := EM.bind_inv hv
      cases hv
      simp [(cells_ok xs (.val c :: stk) s1 hh.succ).2 _ _ h2]

theorem makeFun_ok {id : Nat} {xs : List Name} (hh : HOk h stk.length) :
    Sim (cstep O C) n (O.makeFun id xs L cur s) (.run (cFun id xs h k) ⟨stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  unfold Ops.makeFun cFun
  by_cases hx : xs.isEmpty = true
  · simp only [hx, ↓reduceIte]
    exact Sim.step (abs O C) (s_const _) (call_ok rfl)
  · rw [ite_eq_right hx, ite_eq_right hx]
    have hc := cells_ok (O := O) (C := C) (n := n) (L := L) (cur := cur) (h := h)
      (k := pi h (.tuple xs.length) :: pi h (.const (.code id)) :: pi h (.op .mkFun 1) ::
      pi h (.op (.setFunAttr 8) 2) :: k) xs stk s hh
    refine Sim.bind (abs O C) hc.1 (fun _ _ => rfl) fun cs s' hcs => ?_
    refine Sim.step (abs O C) (s_tuple (by rw [← hc.2 _ _ hcs]; exact takeVals_pushAll cs stk)) ?_
    refine Sim.step (abs O C) (s_const _) ?_
    refine Sim.bind (abs O C) (call_ok rfl) (fun _ _ => thr_cons hh) fun f s'' _ => ?_
    exact call_ok rfl

theorem ListOk.sim {ev : Env X → Option (Val X) → EM X S (List (Val X))} {cd : CoV} {m d : Nat}
    (hl : ListOk O C n ev cd m) (hs : cd h d k <:+ C) (hd : stk.length = d) (hh : HOk h d) :
    Sim (cstep O C) n (ev L cur s) (.run (cd h d k) ⟨stk, L, cur, s⟩)
      (fun vs s => .run k ⟨pushAll vs stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) :=
  (hl hs hd hh).1

/-- Position of the `i`-th item. -/
theorem get_app (l : List (Item X)) (a : Item X) (r : List (Item X)) {i : Nat} (hi : l.length = i) :
    (l ++ a :: r)[i]? = some a := by subst hi; simp

theorem set_set (L : Env X) (x : Name) (v w : Option (Val X)) : (L.set x v).set x w = L.set x w := by
  funext y; by_cases h : y = x <;> simp [Env.set, h]

theorem starArg_ok {sc : Scope} {args : Exprs} {d : Nat} {kw : Cd}
    (h1 : ∀ e, args = .cons (.starred e) .nil → ValOk O C n (evalE O n sc e).val (cE sc e).val)
    (h2 : ValOk O C n (evalStar O n sc args []) (cStar sc args 0))
    (hs : (match (generalizing := false) args with
        | .cons (.starred e) .nil => (cE sc e).val h d kw
        | args => cStar sc args 0 h d (pi h (.op .listToTuple 1) :: kw)) <:+ C)
    (hd : stk.length = d) (hh : HOk h d) :
    Sim (cstep O C) n ((match (generalizing := false) args with
        | .cons (.starred e) .nil => (evalE O n sc e).val L cur
        | args => do
          let l ← evalStar O n sc args [] L cur
          O.call .listToTuple [l] cur : EM X S (Val X)) s)
      (.run (match (generalizing := false) args with
        | .cons (.starred e) .nil => (cE sc e).val h d kw
        | args => cStar sc args 0 h d (pi h (.op .listToTuple 1) :: kw)) ⟨stk, L, cur, s⟩)
      (fun v s => .run kw ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  by_cases he : ∃ e, args = .cons (.starred e) .nil
  · obtain ⟨e, rfl⟩ := he
    exact h1 e rfl hs hd hh
  · split
    · exact absurd ⟨_, rfl⟩ he
    · split at hs
      · exact absurd ⟨_, rfl⟩ he
      · refine Sim.bind (abs O C) (h2 hs hd hh) (fun _ _ => rfl) fun l s' _ => ?_
        exact call_ok rfl

/-- Closing instructions of a call with keywords. -/
theorem callKw_ok {ks vs : List (Val X)} {g : Val X} {w : Option (Val X)} {kws : List Name}
    {a b : Nat} (hv : vs.length = a) (hks : ks.length = b) :
    Sim (cstep O C) n (O.call .callKw (g :: w.toList ++ vs ++ ks ++ [.tup (strs kws)]) cur s)
      (.run (pi h (.const (namesConst kws)) :: pi h (.callKw (a + b)) :: k)
        ⟨pushAll ks (pushAll vs (selfItem w :: .val g :: stk)), L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  refine Sim.step (abs O C) (s_const _) (push_ok ?_)
  have h1 := takeVals_pushAll (vs ++ ks) (selfItem w :: .val g :: stk)
  rw [pushAll_append, List.length_append, hv, hks] at h1
  rw [constVal_names]
  simp [pexec, h1, selfArgs_item]

theorem call_ok' {vs : List (Val X)} {g : Val X} {w : Option (Val X)} {a : Nat}
    (hv : vs.length = a) :
    Sim (cstep O C) n (O.call .call (g :: w.toList ++ vs) cur s)
      (.run (pi h (.call a) :: k) ⟨pushAll vs (selfItem w :: .val g :: stk), L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  refine push_ok ?_
  have h1 := takeVals_pushAll vs (selfItem w :: .val g :: stk)
  rw [hv] at h1
  simp [pexec, h1, selfArgs_item]

theorem keyMap_ok {ks vs : List (Val X)} {c : Const} {m : Nat} (hc : constVal c = .tup ks)
    (hk : ks.length = m) (hv : vs.length = m) :
    Sim (cstep O C) n (O.call .dict (interleave ks vs) cur s)
      (.run (pi h (.const c) :: pi h (.keyMap m) :: k) ⟨pushAll vs stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  refine Sim.step (abs O C) (s_const _) (push_ok ?_)
  have h1 := takeVals_pushAll vs stk
  rw [hv] at h1
  rw [hc]
  simp [pexec, h1, hk]

theorem strs_length (xs : List Name) : (strs xs : List (Val X)).length = xs.length := by
  simp [strs]

theorem evalCmp_stop (O : Ops X S) (n : Nat) (sc : Scope) (a : Val X) (L cur) (s : S) :
    ∀ ops, evalCmp O n sc a ops .nil L cur s = none
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- Stack for a chain of comparisons and its two ends; see `cCmp`. -/
def CmpEnd (O : Ops X S) (C : Cd) (okc : Val X → S → Cfg Cd X S) (L : Env X)
    (cur : Option (Val X)) (stk : List (Item X)) (k : Cd) : Prop :=
  ∀ v s, Star (cstep O C) (.run k ⟨.val v :: stk, L, cur, s⟩) (okc v s)

def CmpFalse (O : Ops X S) (C : Cd) (okc : Val X → S → Cfg Cd X S) (L : Env X)
    (cur : Option (Val X)) (stk : List (Item X)) (ops : List CmpOp) (lc : Nat) : Prop :=
  1 < ops.length → ∀ b v s,
    Star (cstep O C) (.run (lab C lc) ⟨.val v :: .val b :: stk, L, cur, s⟩) (okc v s)

mutual
theorem Frame.store : ∀ (t : Expr) (sc : Scope) (v : Val X),
    Frame t.targets (store O n sc t v cur)
  | .name x, sc, v => by rw [PyBC.store, Expr.targets]; exact .bindName
  | .attr e a, sc, v => by
    rw [PyBC.store]
    exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
  | .subscript e i, sc, v => by
    by_cases h : ∃ lo hi, i = .slice lo hi
    · obtain ⟨lo, hi, rfl⟩ := h
      exact .stop
    · rw [PyBC.store]
      · exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
      · exact fun lo hi e => h ⟨lo, hi, e⟩
  | .tuple es, sc, v => by
    rw [PyBC.store, Expr.targets]
    exact .bind (.lift _) fun f => Frame.storeAll es sc f 0
  | .starred e, sc, v => by rw [PyBC.store, Expr.targets]; exact Frame.store e sc v
  | .const _, _, _ => .stop
  | .slice _ _, _, _ => .stop
  | .binop _ _ _, _, _ => .stop
  | .not _, _, _ => .stop
  | .boolop _ _, _, _ => .stop
  | .compare _ _ _, _, _ => .stop
  | .call _ _ _ _, _, _ => .stop
  | .ifExp _ _ _, _, _ => .stop
  | .list _, _, _ => .stop
  | .set _, _, _ => .stop
  | .dict _, _, _ => .stop
  | .joined _, _, _ => .stop
  | .formatted _ _, _, _ => .stop
  | .comp _ _ _, _, _ => .stop
  | .genexp _ _ _, _, _ => .stop
  | .yield _, _, _ => .stop
  | .absent, _, _ => .stop

theorem Frame.storeAll : ∀ (ts : Exprs) (sc : Scope) (f : Nat → Val X) (i : Nat),
    Frame ts.targets (storeAll O n sc ts f i cur)
  | .nil, _, _, _ => .pure _
  | .cons t ts, sc, f, i => by
    rw [PyBC.storeAll, Exprs.targets]
    exact .bind ((Frame.store t sc _).mono fun y hy => List.mem_append_left _ hy)
      fun _ => (Frame.storeAll ts sc f _).mono fun y hy => List.mem_append_right _ hy
end

theorem Frame.gens : ∀ (g : Gens) (sc : Scope) {xs : List Name} {ev : SM X S (Flow X)},
    (∀ x ∈ g.targets, x ∈ xs) → Frame xs ev → ∀ i0, Frame xs (evalGens O n sc g i0 ev cur)
  | .nil, _, _, _, _, h, _ => h
  | .cons t it ifs rest, sc, xs, ev, ht, h, i0 => by
    rw [Gens.targets] at ht
    have hl : ∀ i : Val X, Frame xs (O.loop cur i (fun x => do
        PyBC.store O n sc t x cur
        if ← PyBC.lift fun L => evalIfs O n sc ifs L cur then evalGens O n sc rest none ev cur
        else Pure.pure Flow.go) n) := by
      intro i
      refine .loop (fun x => ?_) _
      refine .bind ((Frame.store t sc x).mono fun y hy => ht y (List.mem_append_left _ hy))
        fun _ => .bind (.lift _) fun b => ?_
      cases b with
      | true => exact Frame.gens rest sc (fun x hx => ht x (List.mem_append_right _ hx)) h _
      | false => exact .pure _
    cases i0 with
    | none =>
      rw [evalGens]
      exact .bind (.bind (.lift _) fun _ => .lift _) fun v => .bind (.lift _) hl
    | some v =>
      rw [evalGens]
      exact .bind (.pure _) fun v => .bind (.lift _) hl

theorem SM.bind_pure {A : Type} (m : SM X S A) : (m >>= fun a => pure a) = m := by
  funext L s
  match hr : m L s with
  | none => simp only [Bind.bind, hr]
  | some (.error e, L', s') => simp only [Bind.bind, hr]
  | some (.ok a, L', s') => simp only [Bind.bind, hr, pure]

theorem starPos_lt : ∀ (es : Exprs) (i : Nat), es.starPos = some i → i < es.count
  | .nil, _, h => by cases h
  | .cons e es, i, h => by
    unfold Exprs.starPos at h
    split at h
    · contradiction
    · cases h; simp [Exprs.count]
    · rename_i es' _ _ heq
      cases heq
      cases hp : es.starPos with
      | none => simp [hp] at h
      | some j =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        have := starPos_lt es j hp
        simp only [Exprs.count]; omega

theorem sameNext_eq {sc : Scope} {t : Expr} {ts : Exprs} (h : sameNext sc t ts = true) :
    ∃ x ts', t = .name x ∧ ts = .cons (.name x) ts' ∧ sc.kind x = .fast := by
  unfold sameNext at h
  split at h
  · rename_i x y ts'
    split at h
    · rename_i hk
      exact ⟨x, ts', rfl, by simp at h; rw [h], hk⟩
    · cases h
  · cases h

theorem ofList_append (ks : List Const) (c : Const) :
    ((ks ++ [c]).map constVal : List (Val X)) = ks.map constVal ++ [constVal c] := by simp

/-- A plain variable that is stored twice in a row keeps the second value. -/
theorem storeAll_same {sc : Scope} {x : Name} {ts : Exprs} (hk : sc.kind x = .fast)
    (f : Nat → Val X) (i : Nat) (v : Option (Val X)) :
    storeAll O n sc (.cons (.name x) ts) f i cur (L.set x v) s =
      storeAll O n sc (.cons (.name x) ts) f i cur L s := by
  simp only [storeAll, store, bind, Ops.bindName, hk, set_set]

mutual
theorem simE : ∀ (e : Expr) (sc : Scope), EOk O C n (evalE O n sc e) (cE sc e)
  | .const c, _ => .of (ValOk.const c)
  | .name x, sc => .of (ValOk.name sc x)
  | .attr e a, sc => by
    have ih := simE e sc
    have pe := cE_pre e sc
    have hv : ValOk O C n (fun L cur => do
        let v ← (evalE O n sc e).val L cur
        O.call (.attr a) [v] cur) (fun h d k => (cE sc e).val h d (pi h (.op (.attr a) 1) :: k)) := by
      intro h d k stk L cur s hs hd hh
      exact Sim.bind (abs O C) (ih.val hs hd hh) (fun _ _ => rfl) fun v s' _ => call_ok rfl
    rw [evalE, cE]
    refine ⟨hv, (EOk.of hv).cond, ?_⟩
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    refine Sim.bind (abs O C) (ih.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
    by_cases hi : sc.isImport e = true
    · rw [ite_eq_left hi, ite_eq_left hi]
      refine Sim.bind (abs O C) (call_ok rfl) (fun _ _ => rfl) fun g s'' _ => ?_
      exact ⟨1, rfl⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact method_ok
  | .subscript e i, sc => by
    have he := simE e sc
    have hi := simE i sc
    have hsl := simSlice i sc
    by_cases h : ∃ lo hi, i = .slice lo hi
    · obtain ⟨lo, hi, rfl⟩ := h
      rw [evalE, cE]
      refine .of ?_
      intro h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      have s1 := (cE_pre e sc).val.sfx.trans hs
      have s2 := (cE_pre lo sc).val.sfx.trans s1
      refine Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
      refine Sim.bind (abs O C) ((hsl _ _ rfl).1.val s1 (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun a s' _ => ?_
      refine Sim.bind (abs O C) ((hsl _ _ rfl).2.val s2 (congrArg (· + 2) hd) hh.succ.succ)
        (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun b s' _ => ?_
      exact call_ok rfl
    · have h' : ∀ lo hi, i = .slice lo hi → False := fun lo hi e => h ⟨lo, hi, e⟩
      rw [evalE, cE]
      · refine .of ?_
        intro h d k stk L cur s hs hd hh
        dsimp only at hs ⊢
        have s1 := (cE_pre e sc).val.sfx.trans hs
        refine Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
        refine Sim.bind (abs O C) (hi.val s1 (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => thr_cons (hd ▸ hh)) fun a s' _ => ?_
        exact call_ok rfl
      · exact h'
      · exact h'
  | .slice _ _, _ => .of ValOk.stop
  | .binop o l r, sc => by
    have hl := simE l sc
    have hr := simE r sc
    have hc := constOf_ok (O := O) (n := n) (.binop o l r)
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    split
    · rename_i c h1
      have h2 := hc c h1 sc L cur s
      rw [evalE] at h2
      exact Sim.eq h2.symm ⟨1, rfl⟩
    · rename_i h1
      simp only [h1] at hs
      have s1 := (cE_pre l sc).val.sfx.trans hs
      refine Sim.bind (abs O C) (hl.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
      refine Sim.bind (abs O C) (hr.val s1 (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun a s' _ => ?_
      exact call_ok rfl
  | .not e, sc => by
    have ih := simE e sc
    rw [evalE, cE]
    refine ⟨?_, ?_, CalleeOk.stop⟩
    · intro h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      refine Sim.bind (abs O C) (ih.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
      refine Sim.bind (abs O C) truth_ok (fun _ _ => rfl) fun b s' _ => ?_
      exact ⟨1, rfl⟩
    · intro c l h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      refine Sim.bind (abs O C) (ih.cond hs hd hh) (fun _ _ => rfl) fun b s' _ => ?_
      refine ⟨0, ?_⟩
      cases b <;> cases c <;> rfl
  | .boolop isOr es, sc => by
    rw [evalE, cE]
    exact ⟨simBool es sc isOr, fun hs hd hh => simBoolC es sc isOr hs hd hh, CalleeOk.stop⟩
  | .compare l ops rs, sc => by
    have hl := simE l sc
    rw [evalE, cE]
    refine ⟨?_, ?_, CalleeOk.stop⟩
    · intro h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      by_cases h0 : ops.length ≠ rs.count
      · rw [ite_eq_left h0] at hs; rw [ite_eq_left h0, ite_eq_left h0]; exact Sim.stop hs
      rw [ite_eq_right h0] at hs; rw [ite_eq_right h0, ite_eq_right h0]
      have h0 : ops.length = rs.count := Decidable.not_not.mp h0
      have s1 := (cE_pre l sc).val.sfx.trans hs
      refine Sim.bind (abs O C) (hl.val hs hd hh) (fun _ _ => rfl) fun a s' _ => ?_
      by_cases h1 : ops.length = 1
      · rw [ite_eq_left h1] at s1 ⊢
        exact simCmp rs sc ops h0 s1 hd hh (fun v s => ⟨0, rfl⟩) fun h2 => by omega
      · rw [ite_eq_right h1] at s1 ⊢
        have s2 := (cCmp_pre rs sc ops).sfx.trans s1
        refine simCmp rs sc ops h0 s1 hd hh (fun v s => ⟨1, ?_⟩) fun _ b v s => ?_
        · show Cfg.run (lab C k.length) _ = _
          rw [lab_suffix (sfx1 (sfx1 (sfx1 s2)))]
        · rw [lab_suffix (sfx1 s2)]
          exact ⟨2, rfl⟩
    · intro c j h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      by_cases h0 : ops.length ≠ rs.count
      · rw [ite_eq_left h0] at hs; rw [ite_eq_left h0, ite_eq_left h0]; exact Sim.stop hs
      rw [ite_eq_right h0] at hs; rw [ite_eq_right h0, ite_eq_right h0]
      have h0 : ops.length = rs.count := Decidable.not_not.mp h0
      have s1 := (cE_pre l sc).val.sfx.trans hs
      refine Sim.bind (abs O C) (hl.val hs hd hh) (fun _ _ => rfl) fun a s' _ => ?_
      by_cases h1 : ops.length = 1
      · rw [ite_eq_left h1] at s1 ⊢
        exact simCmpC rs sc ops h0 s1 hd hh (fun b s => ⟨0, rfl⟩) fun h2 => by omega
      · rw [ite_eq_right h1] at s1 ⊢
        have s2 := (Pre.suffix (cCmpC_pre rs sc ops c) (_, _, _, _) _).trans s1
        have s3 : k <:+ C := by
          cases c
          · exact sfx1 (sfx1 (sfx1 s2))
          · exact sfx1 (sfx1 s2)
        refine simCmpC rs sc ops h0 s1 hd hh (fun b s => ?_) fun _ b s => ?_
        · by_cases hb : b = c
          · rw [ite_eq_left hb, ite_eq_left hb]; exact ⟨0, rfl⟩
          · rw [ite_eq_right hb, ite_eq_right hb]
            exact ⟨1, by show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s3]⟩
        · rw [lab_suffix (sfx1 s2)]
          cases c
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
  | .call f args kws kvs, sc => by
    have hf := simE f sc
    have hargs : ListOk O C n (evalEs O n sc args) (cEs sc args) args.count := simEs args sc
    have hkvs : ListOk O C n (evalEs O n sc kvs) (cEs sc kvs) kvs.count := simEs kvs sc
    have hstar := simStar args sc
    have hone := simOne args sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    by_cases h0 : kws.length ≠ kvs.count
    · rw [ite_eq_left h0] at hs; rw [ite_eq_left h0, ite_eq_left h0]; exact Sim.stop hs
    rw [ite_eq_right h0] at hs; rw [ite_eq_right h0, ite_eq_right h0]
    have h0 : kws.length = kvs.count := Decidable.not_not.mp h0
    by_cases h1 : args.hasStar = true
    · rw [ite_eq_left h1] at hs; rw [ite_eq_left h1, ite_eq_left h1]
      have s1 := (cE_pre f sc).val.sfx.trans hs
      refine Sim.bind (abs O C) (hf.val hs hd hh) (fun _ _ => rfl) fun g s' _ => ?_
      refine Sim.step (abs O C) s_null ?_
      have hh2 : HOk h (Item.null :: Item.val g :: stk).length := by
        subst hd; exact hh.succ.succ
      refine Sim.bind (abs O C) (starArg_ok hone (fun hs hd hh => hstar [] rfl hs hd hh)
        (sfx1 s1) (congrArg (· + 2) hd) (hd ▸ hh2)) (fun _ _ => thr_app (hd ▸ hh) [_, _])
        fun a s' _ => ?_
      have s2 := (Pre.suffix (starArg_pre (A := Unit) sc args (fun _ _ => h) (fun _ _ => d + 2) .id
        (cStar_pre args sc 0) (starOne_pre args sc)) () _).trans (sfx1 s1)
      by_cases h2 : kws.isEmpty = true
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact push_ok rfl
      · rw [ite_eq_right h2] at s2; rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : kvs.count = 1
        · rw [ite_eq_left h3] at s2; rw [ite_eq_left h3]
          refine Sim.step (abs O C) (s_const _) ?_
          have hl := hkvs (L := L) (cur := cur) (s := s')
            (stk := .val (constVal (.str (kws.headD 0))) :: .val a :: .null :: .val g :: stk)
            (sfx1 s2) (congrArg (· + 4) hd) (hh.mono (by omega))
          refine Sim.bind (abs O C) hl.1 (fun _ _ => thr_app (hd ▸ hh) [_, _, _, _]) fun vs s'' hv => ?_
          have hlen := hl.2 _ _ hv
          match kws, vs, h0.trans h3, hlen.trans h3 with
          | [x], [v], _, _ =>
            refine Sim.bind (abs O C) (call_ok rfl) (fun _ _ => thr_app (hd ▸ hh) [_, _, _])
              fun r s'' _ => ?_
            exact push_ok rfl
        · rw [ite_eq_right h3] at s2; rw [ite_eq_right h3]
          have hl := hkvs (L := L) (cur := cur) (s := s')
            (stk := .val a :: .null :: .val g :: stk)
            s2 (congrArg (· + 3) hd) (hh.mono (by omega))
          refine Sim.bind (abs O C) hl.1 (fun _ _ => thr_app (hd ▸ hh) [_, _, _]) fun vs s'' hv => ?_
          refine Sim.bind (abs O C) (keyMap_ok (constVal_names kws)
            (by rw [strs_length, h0]) (hl.2 _ _ hv)) (fun _ _ => thr_app (hd ▸ hh) [_, _, _])
            fun r s'' _ => ?_
          exact push_ok rfl
    · rw [ite_eq_right h1] at hs; rw [ite_eq_right h1, ite_eq_right h1]
      have s1 := (cE_pre f sc).callee.sfx.trans hs
      have s2 := (cEs_pre args sc).sfx.trans s1
      refine Sim.bind (abs O C) (hf.callee hs hd hh) (fun _ _ => rfl) fun r s' _ => ?_
      obtain ⟨g, w⟩ := r
      have hl := hargs (L := L) (cur := cur) (s := s') (stk := selfItem w :: .val g :: stk)
        s1 (congrArg (· + 2) hd) hh.succ.succ
      refine Sim.bind (abs O C) hl.1 (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun vs s'' hv => ?_
      have hlen := hl.2 _ _ hv
      by_cases h2 : kws.isEmpty = true
      · rw [ite_eq_left h2, ite_eq_left h2]
        exact call_ok' hlen
      · rw [ite_eq_right h2] at s2; rw [ite_eq_right h2, ite_eq_right h2]
        have hk := hkvs (L := L) (cur := cur) (s := s'')
          (stk := pushAll vs (selfItem w :: .val g :: stk)) s2
          (by rw [pushAll_length, hlen]; simp [hd]) (hh.mono (by omega))
        refine Sim.bind (abs O C) hk.1 (fun _ _ => ?_) fun ks s3 hks => ?_
        · rw [pushAll_eq, thr_app (by subst hd; exact hh.succ.succ)]
          exact thr_app (hd ▸ hh) [_, _]
        · exact callKw_ok hlen (hk.2 _ _ hks)
  | .ifExp c a b, sc => by
    have hc := simE c sc
    have ha := simE a sc
    have hb := simE b sc
    rw [evalE, cE]
    refine ⟨?_, ?_, CalleeOk.stop⟩
    · intro h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      have s1 := ((cE_pre c sc).cond false).sfx.trans hs
      have s2 := sfx1 ((cE_pre a sc).val.sfx.trans s1)
      have s3 := (cE_pre b sc).val.sfx.trans s2
      refine Sim.bind (abs O C) (hc.cond hs hd hh) (fun _ _ => rfl) fun t s' _ => ?_
      cases t with
      | true =>
        exact (ha.val s1 hd hh).after (fun v s _ => ⟨1, by
          show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s3]⟩) fun _ _ => rfl
      | false =>
        show Sim _ _ _ (.run (lab C _) _) _ _
        rw [lab_suffix s2]
        exact hb.val s2 hd hh
    · intro cc l h d k stk L cur s hs hd hh
      dsimp only at hs ⊢
      have s1 := ((cE_pre c sc).cond false).sfx.trans hs
      have s2 := sfx1 (((cE_pre a sc).cond cc).sfx.trans s1)
      have s3 := ((cE_pre b sc).cond cc).sfx.trans s2
      refine Sim.bind (abs O C) (hc.cond hs hd hh) (fun _ _ => rfl) fun t s' _ => ?_
      cases t with
      | true =>
        refine (ha.cond s1 hd hh).after (fun v s _ => ?_) fun _ _ => rfl
        by_cases hv : v = cc
        · rw [ite_eq_left hv, ite_eq_left hv]; exact ⟨0, rfl⟩
        · rw [ite_eq_right hv, ite_eq_right hv]
          exact ⟨1, by show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s3]⟩
      | false =>
        show Sim _ _ _ (.run (lab C _) _) _ _
        rw [lab_suffix s2]
        exact hb.cond s2 hd hh
  | .tuple es, sc => by
    have hes : ListOk O C n (evalEs O n sc es) (cEs sc es) es.count := simEs es sc
    have hstar := simStar es sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    by_cases h1 : es.hasStar = true
    · rw [ite_eq_left h1] at hs; rw [ite_eq_left h1, ite_eq_left h1]
      refine Sim.bind (abs O C) (hstar [] rfl hs hd hh) (fun _ _ => rfl) fun l s' _ => ?_
      exact call_ok rfl
    · rw [ite_eq_right h1] at hs; rw [ite_eq_right h1, ite_eq_right h1]
      split
      · rename_i cs h2
        have h3 := (constsOf_ok (O := O) (n := n) es cs h2).1 sc L cur s
        refine Sim.eq (r := some (.ok (.tup (constVals cs)), s)) ?_ ⟨1, rfl⟩
        simp only [bind, h3, pure]
      · rename_i h2
        simp only [h2] at hs
        have hl := hes (L := L) (cur := cur) (s := s) hs hd hh
        refine Sim.bind (abs O C) hl.1 (fun _ _ => rfl) fun vs s' hv => ?_
        exact ⟨1, s_tuple (by rw [← hl.2 _ _ hv]; exact takeVals_pushAll vs stk)⟩
  | .list es, sc => by
    have hes : ListOk O C n (evalEs O n sc es) (cEs sc es) es.count := simEs es sc
    have hstar := simStar es sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    by_cases h1 : es.hasStar = true
    · rw [ite_eq_left h1] at hs; rw [ite_eq_left h1, ite_eq_left h1]
      exact hstar [] rfl hs hd hh
    · rw [ite_eq_right h1] at hs; rw [ite_eq_right h1, ite_eq_right h1]
      have gen : cEs sc es h d (pi h (.op .list es.count) :: k) <:+ C →
          Sim (cstep O C) n ((do
            let vs ← evalEs O n sc es L cur
            O.call .list vs cur : EM X S (Val X)) s)
            (.run (cEs sc es h d (pi h (.op .list es.count) :: k)) ⟨stk, L, cur, s⟩)
            (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩)
            (fun e s => thr C h stk cur e L s) := by
        intro hs
        have hl := hes (L := L) (cur := cur) (s := s) hs hd hh
        refine Sim.bind (abs O C) hl.1 (fun _ _ => rfl) fun vs s' hv => ?_
        exact call_ok (by rw [← hl.2 _ _ hv]; exact takeVals_pushAll vs stk)
      cases h2 : constsOf es with
      | none => simp only [h2] at hs ⊢; exact gen hs
      | some cs =>
        cases h3 : decide (2 < es.count) with
        | false => simp only [h2, h3] at hs ⊢; exact gen hs
        | true =>
          simp only [h2, h3] at hs ⊢
          refine Sim.bind (abs O C) (call_ok rfl) (fun _ _ => rfl) fun l s' _ => ?_
          refine Sim.step (abs O C) (s_const _) ?_
          refine Sim.bind (abs O C) (drop_ok (stk := .val l :: stk) rfl)
            (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
          exact ⟨0, rfl⟩
  | .set es, sc => by
    have hes : ListOk O C n (evalEs O n sc es) (cEs sc es) es.count := simEs es sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    by_cases h1 : es.hasStar = true
    · rw [ite_eq_left h1] at hs; rw [ite_eq_left h1, ite_eq_left h1]; exact Sim.stop hs
    · rw [ite_eq_right h1] at hs; rw [ite_eq_right h1, ite_eq_right h1]
      have hl := hes (L := L) (cur := cur) (s := s) hs hd hh
      refine Sim.bind (abs O C) hl.1 (fun _ _ => rfl) fun vs s' hv => ?_
      exact call_ok (by rw [← hl.2 _ _ hv]; exact takeVals_pushAll vs stk)
  | .dict kvs, sc => by
    have hes : ListOk O C n (evalEs O n sc kvs) (cEs sc kvs) kvs.count := simEs kvs sc
    have hvals := simVals kvs sc
    have hadd := simAdd kvs sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    by_cases h1 : kvs.count ≤ 2 * bigDict
    · rw [ite_eq_left h1] at hs; rw [ite_eq_left h1, ite_eq_left h1]
      have gen : cEs sc kvs h d (pi h (.op .dict kvs.count) :: k) <:+ C →
          Sim (cstep O C) n ((do
            let vs ← evalEs O n sc kvs L cur
            O.call .dict vs cur : EM X S (Val X)) s)
            (.run (cEs sc kvs h d (pi h (.op .dict kvs.count) :: k)) ⟨stk, L, cur, s⟩)
            (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩)
            (fun e s => thr C h stk cur e L s) := by
        intro hs
        have hl := hes (L := L) (cur := cur) (s := s) hs hd hh
        refine Sim.bind (abs O C) hl.1 (fun _ _ => rfl) fun vs s' hv => ?_
        exact call_ok (by rw [← hl.2 _ _ hv]; exact takeVals_pushAll vs stk)
      cases h2 : keyConsts kvs with
      | none => simp only [h2] at hs ⊢; exact gen hs
      | some cs =>
        cases h3 : decide (2 < kvs.count) with
        | false => simp only [h2, h3] at hs ⊢; exact gen hs
        | true =>
          simp only [h2, h3] at hs ⊢
          have hv := hvals cs h2 (L := L) (cur := cur) (s := s) hs hd hh
          refine Sim.bind (abs O C) hv.1 (fun _ _ => rfl) fun vs s' hvs => ?_
          obtain ⟨e1, e2, e3⟩ := hv.2 _ _ hvs
          rw [e1]
          have := keyMap_ok (O := O) (C := C) (n := n) (h := h) (k := k) (stk := stk) (L := L)
            (cur := cur) (s := s') (c := .tuple cs) (ks := constVals cs) (vs := odds vs) rfl e2 e3
          rw [← e1]; rw [← e1] at this; exact this
    · rw [ite_eq_right h1] at hs; rw [ite_eq_right h1, ite_eq_right h1]
      split
      · rename_i h2
        simp only [h2, ↓reduceIte] at hs
        exact Sim.stop hs
      · rename_i h2
        rw [ite_eq_right h2] at hs
        refine Sim.bind (abs O C) (call_ok rfl) (fun _ _ => rfl) fun dv s' _ => ?_
        exact hadd (bigDict + 1) [] [] [] _ (fun _ => ⟨rfl, rfl, rfl⟩) rfl rfl (sfx1 hs) hd hh
  | .starred _, _ => .of ValOk.stop
  | .joined es, sc => by
    have hes : ListOk O C n (evalEs O n sc es) (cEs sc es) es.count := simEs es sc
    have h1 := simSingle es sc
    by_cases h : ∃ e, es = .cons e .nil
    · obtain ⟨e, rfl⟩ := h
      rw [evalE, cE]; exact .of (h1 _ rfl).val
    · rw [evalE, cE]
      · refine .of ?_
        intro h d k stk L cur s hs hd hh
        dsimp only at hs ⊢
        have hl := hes (L := L) (cur := cur) (s := s) hs hd hh
        refine Sim.bind (abs O C) hl.1 (fun _ _ => rfl) fun vs s' hv => ?_
        exact call_ok (by rw [← hl.2 _ _ hv]; exact takeVals_pushAll vs stk)
      · exact fun e x => h ⟨e, x⟩
      · exact fun e x => h ⟨e, x⟩
  | .formatted e f, sc => by
    have he := simE e sc
    have hf := simE f sc
    by_cases h : f = .absent
    · subst h
      rw [evalE, cE]
      refine .of ?_
      intro h d k stk L cur s hs hd hh
      exact Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => call_ok rfl
    · rw [evalE, cE]
      · refine .of ?_
        intro h d k stk L cur s hs hd hh
        dsimp only at hs ⊢
        have s1 := (cE_pre e sc).val.sfx.trans hs
        refine Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
        refine Sim.bind (abs O C) (hf.val s1 (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => thr_cons (hd ▸ hh)) fun a s' _ => ?_
        exact call_ok rfl
      · exact h
      · exact h
  | .comp kd elt gens, sc => by
    have he := simE elt (sc.within gens.targets)
    have hf : ValOk O C n (evalFirst O n sc gens) (cFirst sc gens) := simFirst gens sc
    have hg := simGens gens (sc.within gens.targets) true
    rw [evalE, cE]
    by_cases h0 : gens.targets.isEmpty = true
    · rw [ite_eq_left h0]; simp only [ite_eq_left h0]; exact .of ValOk.stop
    · rw [ite_eq_right h0]; simp only [ite_eq_right h0]
      refine .of ?_
      intro h d k stk L cur s hs hd hh
      obtain ⟨ys, z, hyz⟩ : ∃ ys z, dedup gens.targets = ys ++ [z] := by
        have hne : dedup gens.targets ≠ [] := by
          intro h1
          cases ht : gens.targets with
          | nil => simp [ht] at h0
          | cons x xs => rw [ht] at h1; cases h1
        exact ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
      have hne : gens ≠ .nil := by intro h1; subst h1; exact h0 rfl
      refine comp_ok (ev2 := fun i acc => evalGens O n (sc.within gens.targets) gens (some i) (do
          let v ← lift fun L => (evalE O n (sc.within gens.targets) elt).val L cur
          let _ ← lift fun _ => O.call kd.add [acc, v] cur
          pure .go) cur) hyz (cFirst_pre gens sc) (cGens_pre gens _ _ _ (fun _ =>
          (cE_pre elt _).val.at _ _ (.cons _ .id))) (compOut_pre _) hs hd ?_ ?_ ?_ ?_
      · exact fun K hK => hf hK hd hh
      · intro i acc s hc sv K hK hsv hhc
        refine hg gens.count (P := fun st => st[gens.count]? = some (.val acc))
          (cd := fun i h d k => (cE (sc.within gens.targets) elt).val h d
            (pi h (.into kd.add 1 i) :: k))
          (fun _ => (cE_pre elt _).val.at _ _ (.cons _ .id)) ?_ (some i) rfl (fun _ => hne) hK
          (by simp [hsv, hd]; omega) hhc ?_
        · intro h d k stk L s hs hd hh hP
          refine SimM.lift_bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
          refine SimM.lift_bind (abs O C) (drop_ok (stk := stk) (by simp [pexec, takeVals, hP]))
            (fun _ _ => rfl) fun _ s' _ => ?_
          exact .pure (.refl _ _) ⟨rfl, rfl⟩
        · intro its hits
          rw [get_app _ _ _ (by simp [hits])]
      · intro i acc
        refine Frame.gens gens _ (fun x hx => hx) ?_ _
        exact .bind (.lift _) fun v => .bind (.lift _) fun _ => .pure _
      · intro K v L' s hL hK hk
        have hlen : (dedup gens.targets).length - 1 = ys.length := by simp [hyz]
        unfold compOut
        have h1 := swap_at (O := O) (C := C) (h := h) (stk := stk) (L := L') (cur := cur) (s := s)
          (k := restores h (dedup gens.targets).reverse K) (.val v) (itemOf (L z))
          (ys.reverse.map (fun x => itemOf (L x))) (i := ys.length) (by simp)
        rw [hlen]
        refine Star.head h1 ?_
        have hr := restores_ok (O := O) (C := C) (h := h) (k := K) (cur := cur) (s := s)
          (stk := .val v :: stk) L (dedup gens.targets).reverse L'
        have e1 : (dedup gens.targets).reverse.map (fun x => itemOf (L x)) ++ Item.val v :: stk =
            itemOf (L z) :: (ys.reverse.map (fun x => itemOf (L x)) ++ .val v :: stk) := by
          simp [hyz]
        have e2 : (fun y => if (dedup gens.targets).reverse.contains y then L y else L' y) = L := by
          funext y
          by_cases hy : y ∈ gens.targets
          · simp [mem_dedup, hy]
          · simp [mem_dedup, hy, hL y hy]
        rw [e1, e2] at hr
        refine hr.trans ⟨1, ?_⟩
        rw [hK]
        show Cfg.run (lab C k.length) _ = _
        rw [lab_suffix hk]
  | .genexp id elt gens, sc => by
    have hf : ValOk O C n (evalFirst O n sc gens) (cFirst sc gens) := simFirst gens sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    dsimp only at hs ⊢
    refine Sim.bind (abs O C) (makeFun_ok (hd ▸ hh)) (fun _ _ => rfl) fun f s' _ => ?_
    have s1 := (Pre.suffix (cFun_pre (A := Unit) id _ (fun _ _ => h) .id) () _).trans hs
    refine Sim.bind (abs O C) (hf s1 (congrArg (· + 1) hd) hh.succ)
      (fun _ _ => thr_cons (hd ▸ hh)) fun i s' _ => ?_
    exact push_ok rfl
  | .yield e, sc => by
    have he := simE e sc
    rw [evalE, cE]
    refine .of ?_
    intro h d k stk L cur s hs hd hh
    exact Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => call_ok rfl
  | .absent, _ => .of (ValOk.const .none)

theorem simSingle : ∀ (es : Exprs) (sc : Scope) (e : Expr), es = .cons e .nil →
    EOk O C n (evalE O n sc e) (cE sc e)
  | .cons e .nil, sc, _, rfl => simE e sc

theorem simStarred : ∀ (e : Expr) (sc : Scope) (e' : Expr), e = .starred e' →
    EOk O C n (evalE O n sc e') (cE sc e')
  | .starred e, sc, _, rfl => simE e sc

theorem simSlice : ∀ (i : Expr) (sc : Scope) (lo hi : Expr), i = .slice lo hi →
    EOk O C n (evalE O n sc lo) (cE sc lo) ∧ EOk O C n (evalE O n sc hi) (cE sc hi)
  | .slice lo hi, sc, _, _, rfl => ⟨simE lo sc, simE hi sc⟩

theorem simOne : ∀ (es : Exprs) (sc : Scope) (e : Expr), es = .cons (.starred e) .nil →
    ValOk O C n (evalE O n sc e).val (cE sc e).val
  | .cons (.starred e) .nil, sc, _, rfl => (simE e sc).val

theorem simBool : ∀ (es : Exprs) (sc : Scope) (isOr : Bool),
    ValOk O C n (evalBool O n sc isOr es) (cBool sc isOr es)
  | .nil, _, _ => ValOk.stop
  | .cons e .nil, sc, isOr => by
    rw [cBool, show evalBool O n sc isOr (.cons e .nil) = (evalE O n sc e).val from
      funext fun L => funext fun cur => by rw [evalBool]]
    exact (simE e sc).val
  | .cons e (.cons e2 es), sc, isOr => by
    have he := simE e sc
    have ih : ValOk O C n (evalBool O n sc isOr (.cons e2 es)) (cBool sc isOr (.cons e2 es)) :=
      simBool (.cons e2 es) sc isOr
    rename_i h d k stk L cur s
    intro hs hd hh
    have e1 : cBool sc isOr (.cons e (.cons e2 es)) h d k = (cE sc e).val h d (pi h (.copy 0) ::
        pi h .toBool :: ji h (.pjump isOr) k.length :: pi h .pop ::
        cBool sc isOr (.cons e2 es) h d k) := by rw [cBool]; intro h; cases h
    have e2 : evalBool O n sc isOr (.cons e (.cons e2 es)) L cur = (do
        let v ← (evalE O n sc e).val L cur
        let b ← O.truth v cur
        if b = isOr then pure v else evalBool O n sc isOr (.cons e2 es) L cur) := by
      rw [evalBool]; intro h; cases h
    rw [e1] at hs ⊢
    rw [e2]
    have s1 := (cE_pre e sc).val.sfx.trans hs
    have s2 := sfx1 (sfx1 (sfx1 (sfx1 s1)))
    refine Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
    refine Sim.step (abs O C) s_copy ?_
    refine Sim.bind (abs O C) truth_ok (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
    refine Sim.step (abs O C) s_pjump ?_
    by_cases hb : b = isOr
    · rw [ite_eq_left hb, ite_eq_left hb, lab_suffix ((cBool_pre _ sc isOr).sfx.trans s2)]
      exact ⟨0, rfl⟩
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact Sim.step (abs O C) s_pop (ih s2 hd hh)

theorem simBoolC : ∀ (es : Exprs) (sc : Scope) (isOr : Bool),
    CondOk O C n (evalBoolC O n sc isOr es) (cBoolC sc isOr es)
  | .nil, _, _ => fun hs _ _ => Sim.stop hs
  | .cons e .nil, sc, isOr => by
    have he := simE e sc
    rename_i c l h d k stk L cur s
    intro hs hd hh
    rw [cBoolC] at hs ⊢
    rw [evalBoolC]
    exact he.cond hs hd hh
  | .cons e (.cons e2 es), sc, isOr => by
    have he := simE e sc
    have ih : CondOk O C n (evalBoolC O n sc isOr (.cons e2 es))
      (cBoolC sc isOr (.cons e2 es)) := simBoolC (.cons e2 es) sc isOr
    rename_i c l h d k stk L cur s
    intro hs hd hh
    have e1 : cBoolC sc isOr (.cons e (.cons e2 es)) c l h d k = (cE sc e).cond isOr
        (if isOr = c then l else k.length) h d (cBoolC sc isOr (.cons e2 es) c l h d k) := by
      rw [cBoolC]; intro h; cases h
    have e2 : evalBoolC O n sc isOr (.cons e (.cons e2 es)) L cur = (do
        let b ← (evalE O n sc e).cond L cur
        if b = isOr then pure b else evalBoolC O n sc isOr (.cons e2 es) L cur) := by
      rw [evalBoolC]; intro h; cases h
    rw [e1] at hs ⊢
    rw [e2]
    have s1 := ((cE_pre e sc).cond isOr).sfx.trans hs
    have s2 := (cBoolC_pre _ sc isOr c).sfx.trans s1
    refine Sim.bind (abs O C) (he.cond hs hd hh) (fun _ _ => rfl) fun b s' _ => ?_
    by_cases hb : b = isOr
    · rw [ite_eq_left hb, ite_eq_left hb, hb]
      by_cases hc : isOr = c
      · rw [ite_eq_left hc, ← hc]; exact ⟨0, by simp [steps]⟩
      · rw [ite_eq_right hc, lab_suffix s2]; exact ⟨0, by simp [steps, hc]⟩
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact ih s1 hd hh

theorem simCmp : ∀ (rs : Exprs) (sc : Scope) (ops : List CmpOp) {a : Val X} {lc : Nat}
    {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S} {okc : Val X → S → Cfg Cd X S}, ops.length = rs.count →
    cCmp sc ops rs lc h d k <:+ C → stk.length = d →
    HOk h d → CmpEnd O C okc L cur stk k → CmpFalse O C okc L cur stk ops lc →
    Sim (cstep O C) n (evalCmp O n sc a ops rs L cur s)
      (.run (cCmp sc ops rs lc h d k) ⟨.val a :: stk, L, cur, s⟩) okc
      (fun e s => thr C h stk cur e L s)
  | .nil, _, [] => fun _ hs _ _ _ _ => Sim.stop hs
  | .nil, _, _ :: _ => fun hc => nomatch hc
  | .cons _ _, _, [] => fun hc => nomatch hc
  | .cons r rs, sc, o :: ops => by
    have hr := simE r sc
    rename_i a lc h d k stk L cur s okc
    intro hc hs hd hh he hf
    have hc : ops.length = rs.count := Nat.succ.inj hc
    by_cases h1 : ops = [] ∧ rs = .nil
    · obtain ⟨rfl, rfl⟩ := h1
      rw [cCmp] at hs ⊢
      rw [evalCmp]
      refine Sim.bind (abs O C) (hr.val hs (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
      exact cmp_ok.after (fun v s _ => he v s) fun _ _ => rfl
    · have h2 : ops = [] → rs = .nil → False := fun x y => h1 ⟨x, y⟩
      have e1 : ∀ K, cCmp sc (o :: ops) (.cons r rs) lc h d K = (cE sc r).val h (d + 1)
          (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          pi h (.copy 0) :: pi h .toBool :: ji h (.pjump false) lc :: pi h .pop ::
          cCmp sc ops rs lc h d K) := by
        intro K; rw [cCmp]; exact h2
      rw [e1] at hs ⊢
      rw [evalCmp]
      · have s1 := (cE_pre r sc).val.sfx.trans hs
        refine Sim.bind (abs O C) (hr.val hs (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
        refine Sim.step (abs O C) s_swap (Sim.step (abs O C) s_copy1 ?_)
        refine Sim.bind (abs O C) cmp_ok (fun _ _ => thr_cons (hd ▸ hh)) fun v s' _ => ?_
        refine Sim.step (abs O C) s_copy ?_
        refine Sim.bind (abs O C) truth_ok (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun t s' _ => ?_
        refine Sim.step (abs O C) s_pjump ?_
        have hlen : 1 < (o :: ops).length := by
          cases ops with
          | nil =>
            cases rs with
            | nil => exact absurd rfl (h2 rfl)
            | cons _ _ => cases hc
          | cons o2 ops => simp
        cases t with
        | false => exact Sim.pure (hf hlen b v s')
        | true =>
          refine Sim.step (abs O C) s_pop ?_
          exact simCmp rs sc ops hc (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 s1))))))) hd hh he
            fun hl => hf (by simp at hl ⊢; omega)
      · exact h2

theorem simCmpC : ∀ (rs : Exprs) (sc : Scope) (ops : List CmpOp) {a : Val X} {c : Bool}
    {l lc : Nat} {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X}
    {cur : Option (Val X)} {s : S} {okc : Bool → S → Cfg Cd X S}, ops.length = rs.count →
    cCmpC sc ops rs c l lc h d k <:+ C → stk.length = d → HOk h d →
    (∀ b s, Star (cstep O C) (.run (if b = c then lab C l else k) ⟨stk, L, cur, s⟩) (okc b s)) →
    (1 < ops.length → ∀ b s, Star (cstep O C)
      (.run (lab C lc) ⟨.val b :: stk, L, cur, s⟩) (okc false s)) →
    Sim (cstep O C) n (evalCmpC O n sc a ops rs L cur s)
      (.run (cCmpC sc ops rs c l lc h d k) ⟨.val a :: stk, L, cur, s⟩) okc
      (fun e s => thr C h stk cur e L s)
  | .nil, _, [] => fun _ hs _ _ _ _ => Sim.stop hs
  | .nil, _, _ :: _ => fun hc => nomatch hc
  | .cons _ _, _, [] => fun hc => nomatch hc
  | .cons r rs, sc, o :: ops => by
    have hr := simE r sc
    rename_i a c l lc h d k stk L cur s okc
    intro hc hs hd hh he hf
    have hc : ops.length = rs.count := Nat.succ.inj hc
    by_cases h1 : ops = [] ∧ rs = .nil
    · obtain ⟨rfl, rfl⟩ := h1
      rw [cCmpC] at hs ⊢
      rw [evalCmpC]
      refine Sim.bind (abs O C) (hr.val hs (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
      exact lastCmp_ok.after (fun v s _ => he v s) fun _ _ => rfl
    · have h2 : ops = [] → rs = .nil → False := fun x y => h1 ⟨x, y⟩
      have e1 : ∀ K, cCmpC sc (o :: ops) (.cons r rs) c l lc h d K = (cE sc r).val h (d + 1)
          (pi h (.swap 0) :: pi h (.copy 1) :: pi h (cmpMic o) ::
          testCmp o h (ji h (.pjump false) lc :: cCmpC sc ops rs c l lc h d K)) := by
        intro K; rw [cCmpC]; exact h2
      rw [e1] at hs ⊢
      rw [evalCmpC]
      · have s1 := (cE_pre r sc).val.sfx.trans hs
        have s2 := sfx1 ((Pre.suffix (testCmp_pre (A := Unit) o (fun _ _ => h) .id) () _).trans
          (sfx1 (sfx1 (sfx1 s1))))
        refine Sim.bind (abs O C) (hr.val hs (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
        refine Sim.step (abs O C) s_swap (Sim.step (abs O C) s_copy1 ?_)
        have hlen : 1 < (o :: ops).length := by
          cases ops with
          | nil =>
            cases rs with
            | nil => exact absurd rfl (h2 rfl)
            | cons _ _ => cases hc
          | cons o2 ops => simp
        have ht := testCmp_ok (O := O) (C := C) (n := n) (o := o) (a := a) (b := b) (h := h)
          (k := ji h (.pjump false) lc :: cCmpC sc ops rs c l lc h d k) (stk := .val b :: stk)
          (L := L) (cur := cur) (s := s') (ok := okc)
          (g := fun t => if t = true then evalCmpC O n sc b ops rs L cur else pure false) ?_
        · refine (ht.after (fun _ _ _ => .refl _ _) fun _ _ => thr_cons (hd ▸ hh))
        · intro t s
          refine Sim.step (abs O C) s_pjump ?_
          cases t with
          | false => exact Sim.pure (hf hlen b s)
          | true =>
            exact (simCmpC rs sc ops hc s2 hd hh he fun hl => hf (by simp at hl ⊢; omega)).after
              (fun _ _ _ => .refl _ _) fun _ _ => (thr_cons (hd ▸ hh)).symm
      · exact h2

theorem simEs : ∀ (es : Exprs) (sc : Scope), ListOk O C n (evalEs O n sc es) (cEs sc es) es.count
  | .nil, _ => fun _ _ _ => ⟨⟨0, rfl⟩, fun vs s' h => by cases h; rfl⟩
  | .cons e es, sc => by
    have he := simE e sc
    have ih : ListOk O C n (evalEs O n sc es) (cEs sc es) es.count := simEs es sc
    rename_i h d k stk L cur s
    intro hs hd hh
    rw [cEs] at hs ⊢
    rw [evalEs]
    have s1 := (cE_pre e sc).val.sfx.trans hs
    constructor
    · refine Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
      refine Sim.bind (abs O C) (ih s1 (congrArg (· + 1) hd) hh.succ).1
        (fun _ _ => thr_cons (hd ▸ hh)) fun vs s' _ => ?_
      exact ⟨0, rfl⟩
    · intro vs s' hv
      obtain ⟨v, s2, _, hv⟩ := EM.bind_inv hv
      obtain ⟨ws, s3, h3, hv⟩ := EM.bind_inv hv
      cases hv
      have := (ih (L := L) (cur := cur) (s := s2) (stk := .val v :: stk) s1
        (congrArg (· + 1) hd) hh.succ).2 _ _ h3
      simp [this, Exprs.count]

theorem simStar : ∀ (es : Exprs) (sc : Scope) (acc : List (Val X)) {h : Option Hd} {d m : Nat}
    {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)} {s : S}, acc.length = m →
    cStar sc es m h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (evalStar O n sc es acc L cur s)
      (.run (cStar sc es m h d k) ⟨pushAll acc stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s)
  | .nil, sc, acc => fun hm hs hd hh => call_ok (by rw [← hm]; exact takeVals_pushAll acc _)
  | .cons e es, sc, acc => by
    have he := simE e sc
    have h1 := simStarred e sc
    have ih := simStar es sc
    rename_i h d m k stk L cur s
    intro hacc hs hd hh
    by_cases h0 : ∃ e', e = .starred e'
    · obtain ⟨e', rfl⟩ := h0
      rw [cStar] at hs ⊢
      rw [evalStar]
      refine Sim.bind (abs O C) (call_ok (by rw [← hacc]; exact takeVals_pushAll acc _))
        (fun _ _ => rfl) fun l s' _ => ?_
      refine Sim.bind (abs O C) ((h1 _ rfl).val (sfx1 hs) (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun v s' _ => ?_
      refine Sim.bind (abs O C) (drop_ok (stk := .val l :: stk) rfl)
        (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
      exact simMore es sc (sfx1 ((cE_pre _ sc).val.sfx.trans (sfx1 hs))) hd hh
    · have h2 : ∀ e', e = .starred e' → False := fun e' x => h0 ⟨e', x⟩
      have e1 : cStar sc (.cons e es) m h d k =
          (cE sc e).val h (d + m) (cStar sc es (m + 1) h d k) := by rw [cStar]; exact h2
      rw [e1] at hs ⊢
      rw [evalStar]
      · have hl : (pushAll acc stk).length = d + m := by rw [pushAll_length, hd, hacc]
        refine Sim.bind (abs O C) (he.val hs hl (hh.mono (by omega))) (fun _ _ => ?_)
          fun v s' _ => ?_
        · rw [pushAll_eq, thr_app (hd ▸ hh)]
        · have h3 := ih (acc ++ [v]) (L := L) (cur := cur) (s := s')
            (by simp [hacc]) ((cE_pre e sc).val.sfx.trans hs) hd hh
          rw [pushAll_append] at h3
          exact h3
      · exact h2

theorem simMore : ∀ (es : Exprs) (sc : Scope) {l : Val X} {h : Option Hd} {d : Nat}
    {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)} {s : S},
    cMore sc es h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (evalMore O n sc es l L cur s)
      (.run (cMore sc es h d k) ⟨.val l :: stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s)
  | .nil, _ => fun _ _ _ => ⟨0, rfl⟩
  | .cons e es, sc => by
    have he := simE e sc
    have h1 := simStarred e sc
    rename_i l h d k stk L cur s
    intro hs hd hh
    by_cases h0 : ∃ e', e = .starred e'
    · obtain ⟨e', rfl⟩ := h0
      rw [cMore] at hs ⊢
      rw [evalMore]
      refine Sim.bind (abs O C) ((h1 _ rfl).val hs (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun v s' _ => ?_
      refine Sim.bind (abs O C) (drop_ok (stk := .val l :: stk) rfl)
        (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
      exact simMore es sc (sfx1 ((cE_pre _ sc).val.sfx.trans hs)) hd hh
    · have h2 : ∀ e', e = .starred e' → False := fun e' x => h0 ⟨e', x⟩
      have e1 : cMore sc (.cons e es) h d k =
          (cE sc e).val h (d + 1) (pi h (.into .listAppend 1 0) :: cMore sc es h d k) := by
        rw [cMore]; exact h2
      rw [e1] at hs ⊢
      rw [evalMore]
      · refine Sim.bind (abs O C) (he.val hs (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => thr_cons (hd ▸ hh)) fun v s' _ => ?_
        refine Sim.bind (abs O C) (drop_ok (stk := .val l :: stk) rfl)
          (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
        exact simMore es sc (sfx1 ((cE_pre _ sc).val.sfx.trans hs)) hd hh
      · exact h2

theorem simVals : ∀ (es : Exprs) (sc : Scope) (cs : Consts), keyConsts es = some cs →
    ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X}
    {cur : Option (Val X)} {s : S}, cVals sc es h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (evalEs O n sc es L cur s) (.run (cVals sc es h d k) ⟨stk, L, cur, s⟩)
      (fun vs s => .run k ⟨pushAll (odds vs) stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) ∧
    ∀ vs s', evalEs O n sc es L cur s = some (.ok vs, s') →
      vs = interleave (constVals cs) (odds vs) ∧ (constVals cs : List (Val X)).length = es.count / 2 ∧
        (odds vs).length = es.count / 2
  | .nil, _, cs, hc => fun _ _ _ => by
    cases hc
    exact ⟨⟨0, rfl⟩, fun vs s' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
  | .cons a .nil, _, cs, hc => by cases a <;> cases hc
  | .cons a (.cons v kvs), sc, cs, hc => by
    have hv := simE v sc
    have ih := simVals kvs sc
    rename_i h d k stk L cur s
    intro hs hd hh
    have ⟨c, hc1⟩ : ∃ c, a = .const c := by cases a <;> first | exact ⟨_, rfl⟩ | cases hc
    subst hc1
    simp only [keyConsts] at hc
    cases hk : keyConsts kvs with
    | none => simp [hk] at hc
    | some cs' =>
      simp only [hk, Option.map_some, Option.some.injEq] at hc
      subst hc
      rw [cVals] at hs ⊢
      have s1 := (cE_pre v sc).val.sfx.trans hs
      have e1 : evalEs O n sc (.cons (.const c) (.cons v kvs)) L cur s = (do
          let b ← (evalE O n sc v).val L cur
          let vs ← evalEs O n sc kvs L cur
          pure (constVal c :: b :: vs) : EM X S (List (Val X))) s := by
        simp only [evalEs, bind, evalE, EvE.of, pure]
        generalize (evalE O n sc v).val L cur s = r
        rcases r with _ | ⟨_ | b, s2⟩ <;> try rfl
        dsimp only
        generalize evalEs O n sc kvs L cur s2 = r
        rcases r with _ | ⟨_ | _, _⟩ <;> rfl
      rw [e1]
      constructor
      · refine Sim.bind (abs O C) (hv.val hs hd hh) (fun _ _ => rfl) fun b s' _ => ?_
        refine Sim.bind (abs O C) (ih cs' hk s1 (congrArg (· + 1) hd) hh.succ).1
          (fun _ _ => thr_cons (hd ▸ hh)) fun vs s' _ => ?_
        exact ⟨0, rfl⟩
      · intro vs s' hvs
        obtain ⟨b, s2, _, hvs⟩ := EM.bind_inv hvs
        obtain ⟨ws, s3, h3, hvs⟩ := EM.bind_inv hvs
        cases hvs
        obtain ⟨e2, e3, e4⟩ := (ih cs' hk (L := L) (cur := cur) (s := s2) (stk := .val b :: stk) s1
          (congrArg (· + 1) hd) hh.succ).2 _ _ h3
        refine ⟨?_, ?_, ?_⟩
        · simp only [odds, constVals, interleave]; rw [← e2]
        · simp only [constVals, List.length_cons, Exprs.count, e3]; omega
        · simp only [odds, List.length_cons, Exprs.count, e4]; omega

theorem simAdd : ∀ (es : Exprs) (sc : Scope) (m : Nat) (ks : List Const) (acc ws : List (Val X))
    (dv : Val X), (m ≠ 0 → ks = [] ∧ acc = [] ∧ ws = []) →
    acc = interleave (ks.map constVal) ws → ws.length = ks.length →
    ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X}
    {cur : Option (Val X)} {s : S}, cAdd sc m ks es h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (evalAdd O n sc m dv acc es L cur s)
      (.run (cAdd sc m ks es h d k) ⟨pushAll ws (.val dv :: stk), L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s)
  | .nil, sc, 0, ks, acc, ws, dv => by
    intro _ hacc hws h d k stk L cur s hs hd hh
    have e1 : cAdd sc 0 ks .nil h d k = pi h (.const (.tuple (.ofList ks))) ::
        pi h (.keyMap ks.length) :: pi h (.into .dictUpdate 1 0) :: k := by rw [cAdd]
    rw [e1]
    rw [evalAdd, hacc]
    refine Sim.bind (abs O C) (keyMap_ok (stk := .val dv :: stk)
      (by simp only [constVal, constVals_ofList]) (by simp) hws)
      (fun _ _ => thr_cons (hd ▸ hh)) fun r s' _ => ?_
    refine Sim.bind (abs O C) (drop_ok (stk := .val dv :: stk) rfl)
      (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
    exact ⟨0, rfl⟩
  | .nil, _, _ + 1, _, _, _, dv => by
    intro _ _ _ h d k stk L cur s hs hd hh
    exact Sim.stop hs
  | .cons a .nil, _, 0, _, _, _, dv => by
    intro _ _ _ h d k stk L cur s hs hd hh
    cases a <;> exact Sim.stop hs
  | .cons a .nil, _, _ + 1, _, _, _, dv => by
    intro _ _ _ h d k stk L cur s hs hd hh
    exact Sim.stop hs
  | .cons a (.cons v kvs), sc, m + 1, ks, acc, ws, dv => by
    have ha := simE a sc
    have hv := simE v sc
    have ih := simAdd kvs sc m ks acc ws dv
    intro h0 hacc hws h d k stk L cur s hs hd hh
    obtain ⟨rfl, rfl, rfl⟩ := h0 (Nat.succ_ne_zero m)
    rw [cAdd] at hs ⊢
    rw [evalAdd]
    have s1 := (cE_pre a sc).val.sfx.trans hs
    have s2 := (cE_pre v sc).val.sfx.trans s1
    refine Sim.bind (abs O C) (ha.val hs (congrArg (· + 1) hd) hh.succ)
      (fun _ _ => thr_cons (hd ▸ hh)) fun x s' _ => ?_
    refine Sim.bind (abs O C) (hv.val s1 (congrArg (· + 2) hd) hh.succ.succ)
      (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun y s' _ => ?_
    refine Sim.bind (abs O C) (drop_ok (stk := .val dv :: stk) rfl)
      (fun _ _ => thr_cons (hd ▸ hh)) fun _ s' _ => ?_
    exact ih (fun _ => ⟨rfl, rfl, rfl⟩) hacc hws (sfx1 s2) hd hh
  | .cons a (.cons v kvs), sc, 0, ks, acc, ws, dv => by
    have hv := simE v sc
    have ih := simAdd kvs sc 0
    intro h0 hacc hws h d k stk L cur s hs hd hh
    by_cases hc : ∃ c, a = .const c
    · obtain ⟨c, rfl⟩ := hc
      have e1 : cAdd sc 0 ks (.cons (.const c) (.cons v kvs)) h d k =
          (cE sc v).val h (d + 1 + ks.length) (cAdd sc 0 (ks ++ [c]) kvs h d k) := by rw [cAdd]
      rw [e1] at hs ⊢
      rw [evalAdd]
      have hl : (pushAll ws (.val dv :: stk)).length = d + 1 + ks.length := by
        rw [pushAll_length, hws]; simp [hd]
      refine Sim.bind (abs O C) (hv.val hs hl (hh.mono (by omega))) (fun _ _ => ?_)
        fun y s' _ => ?_
      · rw [pushAll_eq, thr_app (by subst hd; exact hh.succ)]
        exact thr_cons (hd ▸ hh)
      · have h3 := ih (ks ++ [c]) (acc ++ [constVal c, y]) (ws ++ [y]) dv
          (fun h => absurd rfl h)
          (by rw [hacc, ofList_append, interleave_append _ _ _ _ (by simp [hws])])
          (by simp [hws]) (L := L) (cur := cur) (s := s') ((cE_pre v sc).val.sfx.trans hs) hd hh
        rw [pushAll_append] at h3
        exact h3
    · cases a <;> first | exact absurd ⟨_, rfl⟩ hc | exact Sim.stop hs

theorem simFirst : ∀ (g : Gens) (sc : Scope),
    ValOk O C n (evalFirst O n sc g) (cFirst sc g)
  | .nil, _ => ValOk.stop
  | .cons t it ifs rest, sc => by
    have he := simE it sc
    rename_i h d k stk L cur s
    intro hs hd hh
    rw [cFirst] at hs ⊢
    rw [evalFirst]
    exact Sim.bind (abs O C) (he.val hs hd hh) (fun _ _ => rfl) fun v s' _ => call_ok rfl

theorem simGens : ∀ (g : Gens) (sc : Scope) (first : Bool) (i : Nat) {ev : SM X S (Flow X)}
    {cd : Nat → CoV} {cur : Option (Val X)} {P : List (Item X) → Prop},
    (∀ i, PV (cd i)) → BodyOk O C n cur ev (cd i) P →
    ∀ (i0 : Option (Val X)), first = i0.isSome → (first = true → g ≠ .nil) →
    ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {s : S},
    cGens sc g first i cd h d k <:+ C → stk.length = d → HOk h d →
    (∀ its : List (Val X), its.length = g.count → P (its.map Item.val ++ stk)) →
    SimM (cstep O C) n (evalGens O n sc g i0 ev cur L s)
      (.run (cGens sc g first i cd h d k)
        ⟨(match i0 with | some v => [.val v] | none => []) ++ stk, L, cur, s⟩)
      (fun fl L s c' => fl = .go ∧ c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur)
  | .nil, sc, first, i => by
    rename_i ev cd cur P
    intro _ hb i0 hf hne h d k stk L s hs hd hh hP
    cases first with
    | true => exact absurd rfl (hne rfl)
    | false =>
      cases i0 with
      | some v => cases hf
      | none =>
        rw [cGens] at hs ⊢
        rw [evalGens]
        exact hb hs hd hh (hP [] rfl)
  | .cons t it ifs rest, sc, first, i => by
    have hit := simE it sc
    have ht : StoreOk O C n (store O n sc t) (cT sc t) := simStore t sc
    have hifs := fun {l : Nat} {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X}
      {cur : Option (Val X)} {s : S} => simIfs ifs sc (l := l) (h := h) (d := d) (k := k) (stk := stk)
        (L := L) (cur := cur) (s := s)
    rename_i ev cd cur P
    intro hp hb i0 hf hne h d k stk L s hs hd hh hP
    -- the loop, once the value of its iterable is on the stack
    let F : Nat → Option Hd × Nat → Cd → Cd := fun l a k =>
      ji a.1 .forIter k.length :: cT sc t a.1 (a.2 + 1) (cIfs sc ifs l a.1 (a.2 + 1)
        (cGens sc rest false i cd a.1 (a.2 + 1) (jmp l :: k)))
    have pF : Pre (fun (a : Nat × Option Hd × Nat) k => F a.1 a.2 k) := by
      refine .cons _ ((cT_pre t sc).at _ _ ((cIfs_pre ifs sc).at _ _ _ ?_))
      exact (cGens_pre rest sc false i hp).at _ _ (.cons _ .id)
    have hloop : ∀ (v : Val X) (s : S),
        pi h (.op .iter 1) :: (fixHead fun l => F l (h, d) k) <:+ C →
        SimM (cstep O C) n ((do
            let i ← lift fun _ => O.call .iter [v] cur
            O.loop cur i (fun x => do
              store O n sc t x cur
              if ← lift fun L => evalIfs O n sc ifs L cur then evalGens O n sc rest none ev cur
              else pure .go) n : SM X S (Flow X)) L s)
          (.run (pi h (.op .iter 1) :: fixHead fun l => F l (h, d) k) ⟨.val v :: stk, L, cur, s⟩)
          (fun fl L s c' => fl = .go ∧ c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur) := by
      intro v s hs
      refine SimM.lift_bind (abs O C) (call_ok rfl) (fun _ _ => rfl) fun i' s' _ => ?_
      have s1 := sfx1 hs
      unfold fixHead at s1 ⊢
      dsimp only at s1 ⊢
      generalize hl : (F 0 (h, d) k).length = l at s1 ⊢
      have hlen : (F l (h, d) k).length = l := by
        rw [← hl]; exact fixHead_length pF (h, d) k
      have hlab : lab C l = F l (h, d) k := by
        have h9 := lab_suffix s1; rwa [hlen] at h9
      have s2 : k <:+ C := (Pre.suffix pF (l, h, d) k).trans s1
      have s3 := sfx1 s1
      have s4 := (cT_pre t sc).sfx.trans s3
      have s5 := (cIfs_pre ifs sc).sfx.trans s4
      refine (loop_ok (Q := fun _ _ _ _ => False) rfl s2 (hd ▸ hh) ?_ n (Nat.le_refl n) L s').imp
        ?_ (fun _ _ _ => rfl)
      · intro x L s
        refine SimM.bind (abs O C) (ht s3 (congrArg (· + 1) hd) hh.succ) (fun _ _ _ => rfl) ?_
        rintro - L s c' - rfl
        refine SimM.lift_bind (abs O C) (hifs s4 (congrArg (· + 1) hd) hh.succ)
          (fun _ _ => rfl) fun b s' _ => ?_
        cases b with
        | false => exact .pure (.refl _ _) (by show Cfg.run (lab C l) _ = _; rw [hlab])
        | true =>
          refine (simGens rest sc false i hp hb none rfl (fun h => by cases h) s5
            (congrArg (· + 1) hd) hh.succ fun its hits => ?_).after ?_ fun _ _ _ => rfl
          · have := hP (its ++ [i']) (by simp [hits, Gens.count])
            simpa using this
          · rintro fl L s c' - ⟨rfl, rfl⟩
            exact ⟨_, ⟨1, rfl⟩, by show Cfg.run (lab C l) _ = _; rw [hlab]⟩
      · intro fl L s c' _ hc
        cases fl with
        | go => exact ⟨rfl, hc⟩
        | ret r => exact hc.elim
    rw [cGens] at hs ⊢
    cases i0 with
    | some v =>
      rw [evalGens]
      cases first with
      | false => cases hf
      | true => exact hloop v s hs
    | none =>
      rw [evalGens]
      cases first with
      | true => cases hf
      | false =>
        have s1 := (cE_pre it sc).val.sfx.trans hs
        refine SimM.bind (ok := fun v L' s' c' => L' = L ∧ c' = .run (pi h (.op .iter 1) ::
            fixHead fun l => F l (h, d) k) ⟨.val v :: stk, L, cur, s'⟩) (abs O C) ?_
          (fun _ _ _ => rfl) ?_
        · refine SimM.lift_bind (abs O C) (hit.val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
          have := SimM.lift_bind (g := fun a => (pure a : SM X S (Val X)))
            (m := fun (_ : Env X) => O.call .iter [v] cur) (L := L)
            (ok' := fun v L' s' c' => L' = L ∧ c' = Cfg.run (pi h (.op .iter 1) ::
              fixHead fun l => F l (h, d) k) ⟨.val v :: stk, L, cur, s'⟩)
            (er' := thr C h stk cur) (abs O C) (call_ok (O := O) (C := C) (n := n) (o := .iter)
              (m := 1) (args := [v]) (stk := stk) (stk' := .val v :: stk) (h := h) (cur := cur) (s := s') rfl)
            (fun _ _ => rfl) (fun a s'' _ => SimM.pure (.refl _ _) ⟨rfl, rfl⟩)
          rw [SM.bind_pure] at this
          exact this
        · rintro v L' s' c' - ⟨rfl, rfl⟩
          exact hloop v s' (sfx1 s1)

theorem simIfs : ∀ (es : Exprs) (sc : Scope) {l : Nat} {h : Option Hd} {d : Nat}
    {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)} {s : S},
    cIfs sc es l h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (evalIfs O n sc es L cur s) (.run (cIfs sc es l h d k) ⟨stk, L, cur, s⟩)
      (fun b s => .run (if b then k else lab C l) ⟨stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s)
  | .nil, _ => fun _ _ _ => ⟨0, rfl⟩
  | .cons e es, sc => by
    have he := simE e sc
    rename_i l h d k stk L cur s
    intro hs hd hh
    rw [cIfs] at hs ⊢
    rw [evalIfs]
    refine Sim.bind (abs O C) (he.cond hs hd hh) (fun _ _ => rfl) fun b s' _ => ?_
    cases b with
    | true => exact simIfs es sc (((cE_pre e sc).cond false).sfx.trans hs) hd hh
    | false => exact ⟨0, rfl⟩

theorem simStore : ∀ (t : Expr) (sc : Scope), StoreOk O C n (store O n sc t) (cT sc t)
  | .name x, sc => by
    intro hs hd hh
    rw [cT] at hs ⊢
    rw [store]
    exact bindName_ok hs
  | .attr e a, sc => by
    have he := simE e sc
    intro hs hd hh
    rw [cT] at hs ⊢
    rw [store]
    refine SimM.lift_bind (abs O C) (he.val hs (congrArg (· + 1) hd) hh.succ)
      (fun _ _ => thr_cons (hd ▸ hh)) fun o s' _ => ?_
    refine SimM.lift_bind (abs O C) (drop_ok rfl) (fun _ _ => rfl) fun _ s' _ => ?_
    exact .pure (.refl _ _) rfl
  | .subscript e i, sc => by
    have he := simE e sc
    have hi := simE i sc
    intro hs hd hh
    by_cases h : ∃ lo hi, i = .slice lo hi
    · obtain ⟨lo, hi, rfl⟩ := h
      exact SimM.stop hs
    · have h' : ∀ lo hi, i = .slice lo hi → False := fun lo hi e => h ⟨lo, hi, e⟩
      rw [cT] at hs ⊢
      · rw [store]
        · have s1 := (cE_pre e sc).val.sfx.trans hs
          refine SimM.lift_bind (abs O C) (he.val hs (congrArg (· + 1) hd) hh.succ)
            (fun _ _ => thr_cons (hd ▸ hh)) fun o s' _ => ?_
          refine SimM.lift_bind (abs O C) (hi.val s1 (congrArg (· + 2) hd) hh.succ.succ)
            (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun j s' _ => ?_
          refine SimM.lift_bind (abs O C) (drop_ok rfl) (fun _ _ => rfl) fun _ s' _ => ?_
          exact .pure (.refl _ _) rfl
        · exact h'
      · exact h'
      · exact h'
  | .tuple es, sc => by
    intro hs hd hh
    rw [cT] at hs ⊢
    rw [store]
    cases hp : es.starPos with
    | none =>
      simp only [hp] at hs ⊢
      refine SimM.lift_bind (abs O C) unpack_ok (fun _ _ => rfl) fun f s' _ => ?_
      exact simStoreAll es sc f 0 (sfx1 hs) hd hh
    | some i =>
      have hi := starPos_lt es i hp
      simp only [hp] at hs ⊢
      refine SimM.lift_bind (abs O C) unpack_ok (fun _ _ => rfl) fun f s' _ => ?_
      have hw : width i (some (es.count - i - 1)) = es.count := by simp only [width]; omega
      rw [hw]
      exact simStoreAll es sc f 0 (sfx1 hs) hd hh
  | .starred e, sc => by
    intro hs hd hh
    rw [cT] at hs ⊢
    rw [store]
    exact simStore e sc hs hd hh
  | .const _, _ => fun hs _ _ => SimM.stop hs
  | .slice _ _, _ => fun hs _ _ => SimM.stop hs
  | .binop _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .not _, _ => fun hs _ _ => SimM.stop hs
  | .boolop _ _, _ => fun hs _ _ => SimM.stop hs
  | .compare _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .call _ _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .ifExp _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .list _, _ => fun hs _ _ => SimM.stop hs
  | .set _, _ => fun hs _ _ => SimM.stop hs
  | .dict _, _ => fun hs _ _ => SimM.stop hs
  | .joined _, _ => fun hs _ _ => SimM.stop hs
  | .formatted _ _, _ => fun hs _ _ => SimM.stop hs
  | .comp _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .genexp _ _ _, _ => fun hs _ _ => SimM.stop hs
  | .yield _, _ => fun hs _ _ => SimM.stop hs
  | .absent, _ => fun hs _ _ => SimM.stop hs

theorem simStoreAll : ∀ (ts : Exprs) (sc : Scope) (f : Nat → Val X) (i : Nat)
    {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S}, cTs sc ts h d k <:+ C → stk.length = d → HOk h d →
    SimM (cstep O C) n (storeAll O n sc ts f i cur L s)
      (.run (cTs sc ts h d k)
        ⟨(List.range' i ts.count).map (fun i => .val (f i)) ++ stk, L, cur, s⟩)
      (fun _ L s c' => c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur)
  | .nil, _, _, _ => fun _ _ _ => ⟨_, .refl _ _, rfl⟩
  | .cons t ts, sc, f, i => by
    have ht : StoreOk O C n (store O n sc t) (cT sc t) := simStore t sc
    rename_i h d k stk L cur s
    intro hs hd hh
    rw [cTs] at hs ⊢
    dsimp only at hs ⊢
    rw [Exprs.count, List.range'_succ, List.map_cons, List.cons_append]
    by_cases hsame : sameNext sc t ts = true
    · rw [ite_eq_left hsame] at hs ⊢
      obtain ⟨x, ts', rfl, rfl, hk⟩ := sameNext_eq hsame
      have e1 : storeAll O n sc (.cons (.name x) (.cons (.name x) ts')) f i cur L s =
          storeAll O n sc (.cons (.name x) ts') f (i + 1) cur L s := by
        rw [storeAll]
        simp only [store, bind, Ops.bindName, hk]
        exact storeAll_same hk f (i + 1) _
      rw [e1]
      exact SimM.step (abs O C) s_pop (simStoreAll _ sc f (i + 1) (sfx1 hs) hd hh)
    · rw [ite_eq_right hsame] at hs ⊢
      rw [storeAll]
      refine SimM.bind (abs O C) (ht hs (by simp [hd, Nat.add_comm]) (hh.mono (by omega)))
        (fun _ _ _ => thr_app (hd ▸ hh) _) ?_
      rintro - L s c' - rfl
      exact simStoreAll ts sc f (i + 1) ((cT_pre t sc).sfx.trans hs) hd hh
end

end PyBC
