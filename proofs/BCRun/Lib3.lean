import BCRun.Trans

set_option autoImplicit false

/-! General lemmas for the theorems in `Raw/`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Handle Control Store Device memory attr setAttr self? setSelf)

/-- `None` or a byte string. -/
def optB : Option Bytes → V
  | none => noneV
  | some b => bytesV b

attribute [bc] fieldNames rowsOf materialV pathV Place.store.injEq Place.anchor.injEq
@[bc] theorem eqV_pathStr (a b : Place) : eqV (.obj (.pathStr a)) (.obj (.pathStr b)) = some (decide (a = b)) := by
  unfold eqV; rfl
attribute [bc_proc] Nat.reduceAdd Nat.reducePow reduceCtorEq
attribute [bc] true_and and_true false_and and_false true_implies false_implies implies_true

section
open Lean Meta Simp
/-- The arguments of a call with keywords: `splitKw` on a list of a known length. -/
simproc [bc] reduceSplitKw (splitKw _) := fun e => do
  let r ← withDefault do
    let (``Option.some, #[α, p]) := (← whnf e).getAppFnArgs | return none
    let (``Prod.mk, #[β, γ, a, b]) := (← whnf p).getAppFnArgs | return none
    let some xs ← spine a | return none
    let some ys ← spine b | return none
    let ys ← ys.mapM fun y => do
      let (``Prod.mk, #[_, _, x, v]) := (← whnf y).getAppFnArgs | return y
      mkAppM ``Prod.mk #[← whnf x, v]
    return some (mkApp2 (mkConst ``Option.some [Level.zero]) α (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) β γ
      (← mkListLit β.appArg! xs.toList) (← mkListLit γ.appArg! ys.toList)))
  let some r := r | return .continue
  return .visit {expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r))}
end

/-! ### Conditions -/

theorem Done.ite_not {R : Type} {P : R → Prop} {c : Prop} [Decidable (¬c)] {a b : Option R}
    (ha : ¬c → Done P a) (hb : c → Done P b) : Done P (if ¬c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb (Classical.not_not.mp ‹_›)

/-- `conds`, but a negated condition gives the condition itself in the second case. -/
macro "splits" : tactic => `(tactic| repeat' (first
  | with_reducible refine Done.ite_not (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Done.ite (fun _ => ?_) (fun _ => ?_)
  | go))

theorem slice_drop {b : Bytes} {i j : Nat} (h : b.length = j) :
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.slice b i j = b.drop i := by
  subst h; exact slice_all b i

/-! ### Operations of the translation on memory

They take no decision, so the translation goes on in the same state. -/

section
variable {α β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t t' : HM β} {g : α → HM β}
  {w w' w1 : World} {u u1 : Supply} {K : β → B → St → World → Prop} {E : St → World → Prop} {r : HRes β}

theorem runs_at (h : ∀ e, t e w = t' e w') : Runs q t w u r w1 u1 = Runs q t' w' u r w1 u1 := by
  unfold Runs; simp only [h]

theorem ends_at (h : ∀ e, t e w = t' e w') :
    (Ends q txns t w u K E : Except V B × St → Prop) = Ends q txns t' w' u K E := by
  funext x
  rcases x with ⟨_ | _, _⟩ <;> unfold Ends <;> simp only [runs_at h]

@[bc] theorem ends_memory (f : World → α × World) :
    (Ends q txns (memory f >>= g) w u K E : Except V B × St → Prop) =
      Ends q txns (g (f w).1) (f w).2 u K E := ends_at fun _ => rfl
@[bc] theorem ends_attr (x : Ref) (f : Handle → α) :
    (Ends q txns (attr x f >>= g) w u K E : Except V B × St → Prop) =
      Ends q txns (g (f (w.handle x))) w u K E := ends_at fun _ => rfl
@[bc] theorem ends_self (f : Control → α) :
    (Ends q txns (self? f >>= g) w u K E : Except V B × St → Prop) = Ends q txns (g (f w.ctl)) w u K E :=
  ends_at fun _ => rfl
end

@[bc] theorem store_putStore (w : World) (r : Ref) (x : Store) : (putStore w (.store r) x).store r = some x := by
  simp only [putStore, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_same]
@[bc] theorem putStore_putStore (w : World) (r : Ref) (x y : Store) :
    putStore (putStore w (.store r) x) (.store r) y = putStore w (.store r) y := by
  simp only [putStore, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_put]
attribute [bc] Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_same
  Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_put

section
variable (C : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Crypto) (run : Runner) (f : Fn) (y : Yield)
  (cur : Option V) (s : St)
/-- An operator whose first operand is no number is the primitive. -/
@[bc] theorem opc_str (b : BinOp) (t : Nat) (v : V) : (prims C run f y).opc (.binary b false) [.lit (.str t), v] cur s =
    gate (opM C run f y (.binary b false) [.lit (.str t), v]) s := opc_values _ _ _ _ _ _ _ _ rfl
@[bc] theorem opc_bytes (b : BinOp) (t : Nat) (v : V) : (prims C run f y).opc (.binary b false) [.lit (.bytes t), v] cur s =
    gate (opM C run f y (.binary b false) [.lit (.bytes t), v]) s := opc_values _ _ _ _ _ _ _ _ rfl
@[bc] theorem opc_obj (b : BinOp) (x : Obj) (v : V) : (prims C run f y).opc (.binary b false) [.obj x, v] cur s =
    gate (opM C run f y (.binary b false) [.obj x, v]) s := opc_values _ _ _ _ _ _ _ _ rfl
end

/-! ### Dictionaries -/

/-- One key is compared, `k` is the rest of the search. -/
def findStep (r : Option Bool) (v : V) (k : Option (Option V)) : Option (Option V) :=
  match r with
  | some true => some (some v)
  | some false => k
  | none => none
@[bc] theorem findStep_some (b : Bool) (v : V) (k : Option (Option V)) :
    findStep (some b) v k = if b then some (some v) else k := by cases b <;> rfl
@[bc] theorem dictFind_nil (k : V) : dictFind k [] = some none := rfl
@[bc] theorem dictFind_cons (k x v : V) (kvs : List (V × V)) :
    dictFind k ((x, v) :: kvs) = findStep (eqV k x) v (dictFind k kvs) := rfl
/-- One key is compared, `k` is the rest of the dictionary after the change. -/
def putStep (r : Option Bool) (x v y : V) (kvs : List (V × V)) (k : Option (List (V × V))) : Option (List (V × V)) :=
  match r with
  | some true => some ((x, v) :: kvs)
  | some false => k.map ((x, y) :: ·)
  | none => none
@[bc] theorem putStep_some (b : Bool) (x v y : V) (kvs : List (V × V)) (k : Option (List (V × V))) :
    putStep (some b) x v y kvs k = if b then some ((x, v) :: kvs) else k.map ((x, y) :: ·) := by cases b <;> rfl
@[bc] theorem dictPut_nil (k v : V) : dictPut k v [] = some [(k, v)] := rfl
@[bc] theorem dictPut_cons (k v x y : V) (kvs : List (V × V)) :
    dictPut k v ((x, y) :: kvs) = putStep (eqV k x) x v y kvs (dictPut k v kvs) := rfl

/-! ### Displays of lists, sets and dictionaries -/

/-- A list display that CPython makes from one constant tuple. -/
def constList (es : Exprs) : Bool := (constsOf es).isSome && decide (2 < es.count)
simproc [bc] reduceConstList (constList _) := evalHead

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

theorem val_list_plain (es : Exprs) (h : es.hasStar = false) (k : constList es = false) :
    (evalE O n sc (.list es)).val L cur s =
      thenE (evalEs O n sc es L cur s) fun vs s => some (O.opc .list vs cur s) := by
  simp only [evalE, EvE.of, h, Bool.false_eq_true, ite_false]
  have run : ((do let vs ← evalEs O n sc es L cur; O.call .list vs cur : EM Obj St V) s) =
      thenE (evalEs O n sc es L cur s) fun vs s => some (O.opc .list vs cur s) := by
    simp only [em_bind]; eta
  rcases hc : constsOf es with _ | cs
  · exact run
  · have : decide (2 < es.count) = false := by simpa only [constList, hc, Option.isSome_some, Bool.true_and] using k
    rw [this]; exact run

/-- A list display with a star or of constants only. -/
def listOther (es : Exprs) : RE V := (evalE O n sc (.list es)).val L cur s
@[bc] theorem val_list (es : Exprs) : (evalE O n sc (.list es)).val L cur s =
    if es.hasStar then listOther O n sc L cur s es
    else if constList es then listOther O n sc L cur s es
    else thenE (evalEs O n sc es L cur s) fun vs s => some (O.opc .list vs cur s) := by
  split
  · rfl
  · next h =>
    split
    · rfl
    · next k => exact val_list_plain O n sc L cur s es (by simpa using h) (by simpa using k)
end

theorem insertRow_eq {β : Type} (t : List (Nat × β)) (i : Nat) (x : β) :
    Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Sql.insertRow t i x = insertKey t i x := rfl

/-- `insertRows` with the results of its parts. -/
def insertOne (r : Ans (List (Nat × Bytes))) (i : Nat) (b : Bytes) : Ans (List (Nat × Bytes)) :=
  match r with
  | .done n t => putOne (insertKey t i b) n
  | r => r
where
  putOne (r : Option (List (Nat × Bytes))) (n : Nat) : Ans (List (Nat × Bytes)) :=
    match r with
    | some t => .done (n + 1) t
    | none => .fail .SqlIntegrity
@[bc] theorem insertRows_nil (t : List (Nat × Bytes)) : insertRows [] t = .done 0 t := rfl
@[bc] theorem insertRows_cons (v x : V) (rs : List (List V)) (t : List (Nat × Bytes)) :
    insertRows ([v, x] :: rs) t = Ans.int v fun i => Ans.blob x fun b => insertOne (insertRows rs t) i b := rfl
@[bc] theorem insertOne_done (n i : Nat) (b : Bytes) (t : List (Nat × Bytes)) :
    insertOne (.done n t) i b = insertOne.putOne (insertKey t i b) n := rfl
@[bc] theorem insertOne_fail (i : Nat) (b : Bytes) (c : Cls) : insertOne (.fail c) i b = .fail c := rfl
@[bc] theorem putOne_some (n : Nat) (t : List (Nat × Bytes)) : insertOne.putOne (some t) n = .done (n + 1) t := rfl
@[bc] theorem putOne_none (n : Nat) : insertOne.putOne none n = .fail .SqlIntegrity := rfl

/-- `executemany` on a store with the contents `x`. -/
def manyOp (x : Option Store) (p : Part) (q : Name) (rs : List (List V)) (w : World) : Did :=
  match x with
  | none => .fail .SqlOperational
  | some s =>
    match storeMany.lookup q with
    | some f => (f rs s).did (putStore w p)
    | none => .odd
@[bc] theorem runMany_store (r : Ref) (q : Name) (rs : List (List V)) (w : World) :
    runMany (.store r) q rs w = manyOp (w.store r) (.store r) q rs w := rfl
@[bc] theorem manyOp_none (p : Part) (q : Name) (rs : List (List V)) (w : World) :
    manyOp none p q rs w = .fail .SqlOperational := rfl
@[bc] theorem manyOp_some (x : Store) (p : Part) (q : Name) (rs : List (List V)) (w : World) :
    manyOp (some x) p q rs w = match storeMany.lookup q with
      | some f => (f rs x).did (putStore w p)
      | none => .odd := rfl

/-! ### Ends of both runs when no random value was used -/

section
variable {β B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM β} {w w1 : World} {u : Supply}
  {K : β → B → St → World → Prop} {E : St → World → Prop} {s : St}

theorem Ends.ret {b : B} {x : β} (hu : supply s.env = u) (m : s.mode = .live) (qu : q → Quiet s.env)
    (h : Runs q t w u (.ok x) w1 u) (e : K x b s w1) : Ends q txns t w u K E (.ok b, s) := by
  subst hu; exact .returns m qu h e

theorem Ends.exc {v : V} (hu : supply s.env = u) (m : s.mode = .live) (qu : q → Quiet s.env) (x : IsExc v)
    (h : Runs q t w u .raised w1 u) (e : E s w1) : Ends q txns t w u K E (.error v, s) := by
  subst hu; exact .raises m qu x h e
end

theorem Ends.imp {α B : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K K' : α → B → St → World → Prop} {E E' : St → World → Prop} {o : Except V B × St} (h : Ends q txns t w u K E o)
    (hk : ∀ x b s w', K x b s w' → K' x b s w') (he : ∀ s w', E s w' → E' s w') : Ends q txns t w u K' E' o := by
  rcases o with ⟨v | b, s⟩
  · rcases h with ⟨m, qu, x, w', r, e⟩ | h
    · exact .inl ⟨m, qu, x, w', r, he _ _ e⟩
    · exact .inr h
  · obtain ⟨m, qu, x, w', r, e⟩ := h
    exact ⟨m, qu, x, w', r, hk _ _ _ _ e⟩

/-- The same random values are left: from the facts `supply e = supply s.env` in the context. -/
macro "left" : tactic => `(tactic| first | rfl | simp only [bc, *])
/-- No failure so far: from the facts `q → Quiet e` in the context. -/
macro "calm" : tactic => `(tactic| first | assumption | (simp only [bc]; assumption))

/-- Both runs return. The proof of the run of the translation and of the relation of the results. -/
macro "returns" h:term "," e:term : tactic => `(tactic|
  refine Ends.ret (by left) ‹_› (by calm) $h $e)
/-- Both runs raise. -/
macro "raises" h:term "," e:term : tactic => `(tactic|
  refine Ends.exc (by left) ‹_› (by calm) (isExc _ _) $h $e)

theorem Fine.next {e e' : HEnv} {q : Prop} (he : Fine e e') (h : q → Quiet e) : q → Quiet e' :=
  fun x => he.quiet (h x)

/-- The connection of an endpoint has one change count. -/
theorem Ep.count {s : St} {w : World} {r : Ref} {a : Adr} {n m : Nat} (e : Ep s w r a n) (k : Ep s w r a m) :
    m = n := by
  have := e.conn.symm.trans k.conn
  simp only [Option.some.injEq, Cell.conn.injEq] at this
  exact this.2.2.symm

/-- `Post.trans` from one description of the state in between. -/
theorem Post.next {r : Ref} {a : Adr} {n m : Nat} {s s1 s2 : St} {w w1 w2 : World} (h : Post r a n s w s1 w1)
    (e : Ep s1 w1 r a m) (k : Post r a m s1 w1 s2 w2) : Post r a n s w s2 w2 :=
  h.trans fun _ e' => by rw [e.count e']; exact k

theorem PostM.next {c c1 c2 : Nat} {r : Ref} {a : Adr} {n m : Nat} {s s1 s2 : St} {w w1 w2 : World}
    (h : PostM c1 r a n s w s1 w1) (e : Ep s1 w1 r a m) (k : PostM c2 r a m s1 w1 s2 w2) (hc : c1 + c2 ≤ c) :
    PostM c r a n s w s2 w2 := h.trans (fun _ e' => by rw [e.count e']; exact k) hc

/-- After a method of the endpoint: `p : Post r a n s w s1 w1` describes the new state. The facts about `s1` and
`w1` come into the context, `e` and `f` under these names. -/
macro "onward" p:term "," e:ident f:ident fs:ident : tactic => `(tactic| (
  obtain ⟨_, $e, _, _⟩ := PostM.ep $p
  have $f := PostM.files $p
  have $fs := Files.store $f
  have eo := Ep.obj $e
  have ec := Ep.conn $e
  have := Ep.obj_lt $e
  have := Ep.db_lt $e
  have := Ep.pend_lt $e
  have := Ep.obj_db $e
  have := Ep.obj_pend $e
  have := Ep.db_pend $e))

/-- What a method that runs inside a step of the endpoint `r` leaves behind when it raises. As `Post`, but the
store of `r` may differ on the two sides: the step rolls it back. (`executemany` inserts all rows or none, the
translation inserts them one after another.) -/
structure Fell (r : Ref) (a : Adr) (n : Nat) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  files : ∀ x, Files {s'.world with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put s'.world.store r x}
    {w' with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put w'.store r x}
  grow : Grow a.own s s'
  ep : ∃ n', Ep s' w' r a n' ∧ n ≤ n'
  others : ∀ r', r' ≠ r → w'.handle r' = w.handle r'
  ctl : w'.ctl = w.ctl
  mark : (w'.handle r).mark ≤ (w.handle r).mark

theorem Post.fell {r : Ref} {a : Adr} {n : Nat} {s s' : St} {w w' : World} (h : Post r a n s w s' w') :
    Fell r a n s w s' w' := by
  obtain ⟨f, g, ⟨n', e, l, _⟩, o, c, m⟩ := h
  exact ⟨fun x => ⟨by simp only [f.store], f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, g, ⟨n', e, l⟩, o, c, m⟩

/-- A change of the store of `r` on the side of the translation only. -/
theorem Fell.of {r : Ref} {a : Adr} {n : Nat} {s s' : St} {w w' : World} (h : Post r a n s w s' w') (x : Option Store) :
    Fell r a n s w s' {w' with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put s'.world.store r x} := by
  obtain ⟨f, g, ⟨n', ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩, l, _⟩, o, c, m⟩ := h
  exact ⟨fun x => ⟨by simp only [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_put],
    f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩, g, ⟨n', ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩, l⟩, o, c, m⟩

/-- A method that raises after a method that has returned. -/
theorem Fell.next {r : Ref} {a : Adr} {n m : Nat} {s s1 s2 : St} {w w1 w2 : World} (h : Post r a n s w s1 w1)
    (e : Ep s1 w1 r a m) (k : Fell r a m s1 w1 s2 w2) : Fell r a n s w s2 w2 := by
  obtain ⟨n1, e1, l1, _⟩ := h.ep
  have := e1.count e
  subst this
  obtain ⟨n2, e2, l2⟩ := k.ep
  exact ⟨k.files, h.grow.trans k.grow, ⟨n2, e2, Nat.le_trans l1 l2⟩, fun r' x => (k.others r' x).trans (h.others r' x),
    k.ctl.trans h.ctl, Nat.le_trans k.mark h.mark⟩

/-- Closes `Post` or `Fell` from the last known state; `k` compares the files. -/
syntax "posts" term : tactic
macro_rules | `(tactic| posts $k) => `(tactic| first
  | exact PostM.refl $k ‹Ep _ _ _ _ _›
  | exact PostM.mono ‹PostM _ _ _ _ _ _ _ _› (by omega)
  | (post ‹Ep _ _ _ _ _›, $k)
  | exact PostM.next (c2 := 0) ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› (by post ‹Ep _ _ _ _ _›, $k) (by omega)
  | (refine Post.fell ?_; posts $k))

/-- After a function that changes nothing: `hs : s1 = s` and `hw : w1 = w` put the old names back. -/
macro "same" hs:ident hw:ident : tactic => `(tactic| (
  replace $hs := Eq.symm $hs
  replace $hw := Eq.symm $hw
  subst $hs $hw))

/-- Split on the decision of the first disk operation. The two failures are closed. In the remaining case the
context has `supply e = ...` and `q → Quiet e`. The next operation of the translation can be refused. -/
macro "op" e:ident : tactic => `(tactic| focus (
  disk $e he
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.refused nq) | exact Runs.refused nq)
        (by first | posts ‹Files _ _› | posts (Files.putStore ‹Files _ _›))
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.lost nq) | exact Runs.lost nq) (by first | exact Files.undone ‹Files _ _› | exact Files.undone (Files.putStore ‹Files _ _›))
  try simp only [bc] at he
  have hue := he.supply
  have hqe := he.next ‹_›
  clear he))

/-- The effect of an operation of the translation, or that it has none. -/
macro "val" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  first | (simp only [bc, $xs,*]; done) | (simp only [bc, $xs,*]; rfl))

/-- One operation of the translation that succeeds. The arguments rewrite its state. -/
macro "tr1" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  first
    | refine Done.step (Runs.done (by val [$xs,*])) ?_
    | refine Ends.step (Runs.done (by val [$xs,*])) ?_)

/-! ### `os.replace` -/

theorem replacing_split (act : World → World) (s : St) :
    (∃ e, replacing act s = (.ok noneV, (s.setEnv e).setWorld (act s.world)) ∧ Fine s.env e) ∨
    (∃ e, replacing act s = (.error (excV .OSError), s.setEnv e) ∧ Broken s.env e) ∨
    (∃ e, replacing act s = (.error haltV, (s.setEnv e).die) ∧ Broken s.env e) ∨
    ∃ e, replacing act s = (.error haltV, ((s.setEnv e).setWorld (act s.world)).die) ∧ Broken s.env e := by
  unfold replacing
  rcases tick_cases s with ⟨e, h, q⟩ | ⟨x, e, hx, h, q⟩
  · exact .inl ⟨e, by rw [h]; rfl, q⟩
  · rw [h]
    cases x with
    | none => exact absurd rfl hx
    | refuse => exact .inr (.inl ⟨e, rfl, q⟩)
    | late => exact .inr (.inl ⟨e, rfl, q⟩)
    | die => exact .inr (.inr (.inl ⟨e, rfl, q⟩))
    | dieLate => exact .inr (.inr (.inr ⟨e, rfl, q⟩))

section
open Lean Elab Tactic Meta

/-- `disk` for `os.replace`: done, refused, lost before the effect, lost after it. -/
elab "swap" e:ident he:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOfArity ``replacing 2 && !t.hasLooseBVars
    | throwError "no replacement of a file is to be decided"
  let pf ← mkAppM ``replacing_split #[t.getArg! 0, t.getArg! 1]
  let pf ← Term.exprToSyntax pf
  evalTactic (← `(tactic| rcases $pf:term with ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ | ⟨$e, hstep, $he⟩ |
      ⟨$e, hstep, $he⟩ <;> rw [hstep] <;> clear hstep))
end

theorem Files.forget {a w : World} (h : Files a w) : Files a w.lost :=
  ⟨h.store, h.anchor, h.staged, h.stagedAnchor, h.policy, h.site⟩

/-- `op` for `os.replace`: the next operation of the translation is `replace`. The argument says that the
files are the same after the replacement. -/
macro "opReplace" e:ident k:term : tactic => `(tactic| focus (
  swap $e he
  rotate_left
  · try simp only [bc] at he
    go
    exact Ends.refused he (by calm) (by left) ‹_› (isExc _ _)
        (fun nq => by first | exact Runs.bind_raised (Runs.replace_refused nq) | exact Runs.replace_refused nq)
        (by posts ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.replace_lost nq) | exact Runs.replace_lost nq)
        (Files.undone ‹Files _ _›)
  · try simp only [bc] at he
    go
    exact Ends.lost he (by calm) (by left) rfl
        (fun nq => by first | exact Runs.bind_died (Runs.replace_lostLate nq) | exact Runs.replace_lostLate nq)
        (Files.undone (Files.forget $k))
  try simp only [bc] at he
  have hue := he.supply
  have hqe := he.next ‹_›
  clear he))

theorem store_self {w : World} {r : Ref} {x : Store} (h : w.store r = some x) :
    {w with store := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put w.store r (some x)} = w := by
  rw [← h, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put_self]

/-- The files after the anchor of `r` has been replaced on both sides. -/
theorem Files.putAnchor {a w : World} {r : Ref} {x : Nat × Nat} (h : Files a w) :
    Files {a with anchor := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put a.anchor r (some x)}
      {w with anchor := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.put w.anchor r (some x)} :=
  ⟨h.store, by simp only [h.anchor], h.staged, h.stagedAnchor, h.policy, h.site⟩

/-! ### Calls of captured functions

`callee h` uses the theorem `h` about the call that the evaluation has reached. -/

section
variable {α β A B : Type} {q : Prop} {txns txns' : List (Nat × Part × World)} {t : HM α} {g : α → HM β}
  {w : World} {u u' : Supply} {K : β → B → St → World → Prop} {E : St → World → Prop}
  {Kc : α → A → St → World → Prop} {Ec : St → World → Prop} {c : Except V A × St}
  {F : Except V A × St → Option (Except V B × St)}

/-- Both programs call, and go on with the results. `err` and `gone` describe the callers after an exception
and after the loss of the process. -/
theorem Done.callee (hc : Ends q txns' t w u' Kc Ec c) (hx : txns' = txns) (hu : u' = u)
    (ok : ∀ v s1 x w1, s1.mode = .live → (q → Quiet s1.env) → Kc x v s1 w1 →
      Done (Ends q txns (g x) w1 (supply s1.env) K E) (F (.ok v, s1)))
    (err : ∀ v s1 w1, s1.mode = .live → (q → Quiet s1.env) → IsExc v → Ec s1 w1 →
      ∃ v', F (.error v, s1) = some (.error v', s1) ∧ IsExc v' ∧ E s1 w1)
    (gone : ∀ v s1, s1.mode = .dead → ∃ v', F (.error v, s1) = some (.error v', s1)) :
    Done (Ends q txns (t >>= g) w u K E) (F c) := by
  subst hx hu
  rcases c with ⟨v | v, s1⟩
  · rcases hc with ⟨m, qu, x, w1, r, e⟩ | ⟨m, w1, r, e⟩
    · obtain ⟨v', hF, hv, he⟩ := err v s1 w1 m qu x e
      exact ⟨_, hF, .raises m qu hv (.bind_raised r) he⟩
    · obtain ⟨v', hF⟩ := gone v s1 m
      exact ⟨_, hF, .gone m (.bind_died r) e⟩
  · obtain ⟨m, qu, x, w1, r, e⟩ := hc
    exact Done.step r (ok v s1 x w1 m qu e)

/-- `Done.callee` that keeps the run of the translated callee. -/
theorem Done.calleeRun (hc : Ends q txns' t w u' Kc Ec c) (hx : txns' = txns) (hu : u' = u)
    (ok : ∀ v s1 x w1, s1.mode = .live → (q → Quiet s1.env) → Kc x v s1 w1 →
      Runs q t w u (.ok x) w1 (supply s1.env) → Done (Ends q txns (g x) w1 (supply s1.env) K E) (F (.ok v, s1)))
    (err : ∀ v s1 w1, s1.mode = .live → (q → Quiet s1.env) → IsExc v → Ec s1 w1 →
      ∃ v', F (.error v, s1) = some (.error v', s1) ∧ IsExc v' ∧ E s1 w1)
    (gone : ∀ v s1, s1.mode = .dead → ∃ v', F (.error v, s1) = some (.error v', s1)) :
    Done (Ends q txns (t >>= g) w u K E) (F c) := by
  subst hx hu
  refine Done.callee (Kc := fun x v s1 w1 => Kc x v s1 w1 ∧ Runs q t w u' (.ok x) w1 (supply s1.env)) ?_ rfl rfl
    (fun v s1 x w1 m qu k => ok v s1 x w1 m qu k.1 k.2) err gone
  rcases c with ⟨v | v, s1⟩
  · exact hc
  · obtain ⟨m, qu, x, w1, r, e⟩ := hc
    exact ⟨m, qu, x, w1, r, e, r⟩

theorem Done.congr {t t' : HM β} {out : Option (Except V B × St)} (h : t = t')
    (k : Done (Ends q txns t' w u K E) out) : Done (Ends q txns t w u K E) out := h ▸ k
end

section
open Lean Elab Tactic Meta

/-- Use a theorem about the call that the evaluation has reached. The first goal is the rest after the call
has returned; the second one, that what the callee leaves after an exception is what the caller must leave. -/
elab "callee" h:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c := (← instantiateMVars (← inferType e)).appArg!
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Done 3 do throwError "no evaluation{indentExpr target}"
  let out := target.appArg!
  let out ← kabstract out c
  unless out.hasLooseBVars do throwError "the evaluation has not reached the call{indentExpr c}"
  let F ← Term.exprToSyntax (.lam `out (← inferType c) out .default)
  let hc ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.callee (F := $F) $hc ?_ ?_ ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.callee (F := $F) $hc ?_ ?_ ?_ ?_ ?_)
    · first | rfl | assumption | exact Grow.txns (PostM.grow ‹PostM _ _ _ _ _ _ _ _›)
    · left
    rotate_left
    · intro _ _ _ _ _ hx hE
      refine ⟨_, rfl, hx, ?_⟩
      revert hE
      first
        | exact id
        | exact fun hE => PostM.mono hE (by omega)
        | exact fun hE => PostM.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE (by omega)
        | exact Post.fell
        | exact fun hE => Post.fell (Post.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE)
        | exact fun hE => Fell.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE
        | (intro ⟨hs, hw⟩; subst hs hw; posts ‹Files _ _›)
        | intro hE
    · intro _ _ _; exact ⟨_, rfl⟩)))

/-- `callee`, with the run of the translated callee as the last hypothesis. The first goal is the rest after the call
has returned; the second one, that what the callee leaves after an exception is what the caller must leave. -/
elab "calleeRun" h:term : tactic => withMainContext do
  let e ← Tactic.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let c := (← instantiateMVars (← inferType e)).appArg!
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Done 3 do throwError "no evaluation{indentExpr target}"
  let out := target.appArg!
  let out ← kabstract out c
  unless out.hasLooseBVars do throwError "the evaluation has not reached the call{indentExpr c}"
  let F ← Term.exprToSyntax (.lam `out (← inferType c) out .default)
  let hc ← Term.exprToSyntax e
  evalTactic (← `(tactic| focus (
    first
      | refine Done.calleeRun (F := $F) $hc ?_ ?_ ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.calleeRun (F := $F) $hc ?_ ?_ ?_ ?_ ?_)
    · first | rfl | assumption | exact Grow.txns (PostM.grow ‹PostM _ _ _ _ _ _ _ _›)
    · left
    rotate_left
    · intro _ _ _ _ _ hx hE
      refine ⟨_, rfl, hx, ?_⟩
      revert hE
      first
        | exact id
        | exact fun hE => PostM.mono hE (by omega)
        | exact fun hE => PostM.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE (by omega)
        | exact Post.fell
        | exact fun hE => Post.fell (Post.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE)
        | exact fun hE => Fell.next ‹PostM _ _ _ _ _ _ _ _› ‹Ep _ _ _ _ _› hE
        | (intro ⟨hs, hw⟩; subst hs hw; posts ‹Files _ _›)
        | intro hE
    · intro _ _ _; exact ⟨_, rfl⟩)))
end

end BCRun
