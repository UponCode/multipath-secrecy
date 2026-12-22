import Python.Ast
import Python.Kept
import HostDevice
set_option autoImplicit false

/-!
Helper instances and rewriting rules for the manual translation-validation theorems
`Python.MC_*` of the endpoint group: reading back the newer record types, unpacking a pair into
two names, and Python equality on the `purpose` strings.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

/-- A transition record reads back as itself. -/
instance : Round Handover := ⟨fun h => by
  obtain ⟨i,n,d,p⟩ := h
  cases i
  · show (do
      let issuer ← (if issuerText false = "issuer" then some true
        else if issuerText false = "taker" then some false else none)
      let next ← Dec.dec (enc n)
      let document ← Dec.dec (Val.bytes d)
      let place ← Dec.dec (enc p)
      pure ({ issuer := issuer, next := next, document := document, place := place } : Handover)) = _
    simp only [issuerText,Round.round]
    rfl
  · show (do
      let issuer ← (if issuerText true = "issuer" then some true
        else if issuerText true = "taker" then some false else none)
      let next ← Dec.dec (enc n)
      let document ← Dec.dec (Val.bytes d)
      let place ← Dec.dec (enc p)
      pure ({ issuer := issuer, next := next, document := document, place := place } : Handover)) = _
    simp only [issuerText,Round.round]
    rfl⟩

instance : Round Purpose := ⟨fun p => by cases p <;> rfl⟩

instance : EqEnc Purpose := ⟨fun a b => by cases a <;> cases b <;> rfl,fun a => by cases a <;> rfl,fun a b => by cases a <;> cases b <;> rfl⟩

/-- `x, y = v` on a pair. -/
@[simp] theorem bindNames_pair {α β : Type} [Enc α] [Enc β] (env : Locals) (x y : String) (p : α × β) :
    bindNames env [x, y] (enc p) = pure ((env.set x (enc p.1)).set y (enc p.2)) := rfl

/-- `x = v`: one name. -/
@[simp] theorem bindNames_one (env : Locals) (x : String) (v : Val) :
    bindNames env [x] v = pure (env.set x v) := rfl

/-- `x, y = (a, b)` on a literal pair. -/
@[simp] theorem bindNames_tuple2 (env : Locals) (x y : String) (a b : Val) :
    bindNames env [x, y] (.tuple [a, b]) = pure ((env.set x a).set y b) := rfl

/-- `purpose != "ticket"` on an encoded purpose. -/
@[simp] theorem cmp_ne_ticket (p : Purpose) :
    cmpSem .ne (enc p) (.str "ticket") = pure (decide (p ≠ .ticket)) := by
  cases p <;> rfl

/-- A list of (number, bytes) pairs, as `executemany` receives it, reads back element by element. -/
@[simp] theorem decM_list_cons_nat_bytes (a : Nat) (b : Bytes) (vs : List Val) :
    (decM (.list (.tuple [enc a, .bytes b] :: vs)) : M (List (Nat × Bytes))) =
      ((a,b) :: ·) <$> (decM (.list vs) : M (List (Nat × Bytes))) :=
  decM_list_cons_enc (a,b) vs

@[simp] theorem test_ite (c : Prop) (h : Decidable c) (a b : Val) :
    (@ite Val c h a b).test = @ite (M Bool) c h a.test b.test := by
  cases h <;> rfl

omit [Stop] in
@[simp] theorem truthy_ite (c : Prop) (h : Decidable c) (a b : Val) :
    (@ite Val c h a b).truthy = @ite Bool c h a.truthy b.truthy := by
  cases h <;> rfl

/-- A `for` loop with an accumulator against `each`: when one pass of the body, from locals that
hold the state `s`, either fails as the step `f s a` fails or ends with locals that hold
`f`'s new state (and no `yield`), the loop and `each` agree under continuations that agree on
such locals. -/
theorem loop_each {α σ β : Type} [Enc α] (meth : Methods) (gens : Gens) (y : M Out)
    (xs : List String) (body : List Stmt) (f : σ → α → M σ) (Good : σ → Locals → Prop)
    (hstep : ∀ s loc a (k : Out → M β) (k' : σ → M β), Good s loc →
      (∀ s' loc', Good s' loc' → k (.next loc' none) = k' s') →
      (bindNames loc xs (enc a) >>= fun loc1 => exec meth gens y loc1 none body >>= k) = (f s a >>= k')) :
    ∀ (as : List α) (s : σ) (loc : Locals) (K : Out → M β) (K' : σ → M β),
      (∀ s' loc', Good s' loc' → K (.next loc' none) = K' s') → Good s loc →
      (loop meth gens y xs body loc none (as.map enc) >>= K) = (each f s as >>= K')
  | [], s, loc, K, K', hK, h => by
    simp only [List.map_nil,loop,each,pure_bind]
    exact hK s loc h
  | a :: as, s, loc, K, K', hK, h => by
    simp only [List.map_cons,loop,each,bind_assoc]
    exact hstep s loc a _ _ h fun s' loc' h' => by
      simp only [andThen_next]
      exact loop_each meth gens y xs body f Good hstep as s' loc' K K' hK h'

@[simp] theorem decM_none_option {α : Type} [Dec α] : (decM Val.none : M (Option α)) = pure none := rfl
@[simp] theorem decM_material_option (m : Material) :
    (decM (enc m) : M (Option Material)) = pure (some m) := rfl
@[simp] theorem decM_material_option' (m : Material) :
    (decM (Val.obj (.material m)) : M (Option Material)) = pure (some m) := rfl

omit [Stop] in
/-- `answer_action(left, has, match)` with literal arguments, as `simp` leaves them. -/
@[simp] theorem answer_rule_00 (left : Nat) :
    rule Dispatch.answerDecisionTree left 0 0 0 0 = if left = 0 then 0 else 1 :=
  answer_rule left false false
omit [Stop] in
@[simp] theorem answer_rule_10 (left : Nat) :
    rule Dispatch.answerDecisionTree left 1 0 0 0 = if left = 0 then 0 else 2 :=
  answer_rule left true false
omit [Stop] in
@[simp] theorem answer_rule_11 (left : Nat) :
    rule Dispatch.answerDecisionTree left 1 1 0 0 = if left = 0 then 0 else 3 :=
  answer_rule left true true

omit [Stop] in
/-- A `with self._step():` block that returns the value of its body. -/
theorem step_value_map {α : Type} [Enc α] (r : Ref) (X : M Out) (Y : M α)
    (h : X = (fun a => Out.ret (enc a)) <$> Y) :
    Out.value <$> Endpoint.step r X = enc <$> Endpoint.step r Y := by
  rw [h,step_map,Functor.map_map]
  rfl

/-- The row of the `opening` table reads back as itself. -/
instance : Round Opening := ⟨fun o => by
  obtain ⟨k,m,n,l⟩ := o
  show (do
    let key ← Dec.dec (Val.bytes k)
    let masks ← Dec.dec (Val.bytes m)
    let old ← Dec.dec (enc n)
    let left ← Dec.dec (enc l)
    pure ({ key := key, masks := masks, old := old, left := left } : Opening)) = _
  simp only [Round.round]
  rfl⟩

/-- `row is None` on an optional `opening` row: a row is a tuple, not `None`. -/
@[simp] theorem cmp_is_none_opening (o : Option Opening) :
    cmpSem .is_ (enc o) .none = pure o.isNone := by
  cases o <;> rfl

omit [Stop] in
theorem still_mayRefuse : Still mayRefuse := still_look _

omit [Stop] in
/-- A pure map of the result moves into `try: ... except BaseException: ...; raise`. -/
theorem map_cleanup {α β : Type} (f : α → β) (body : M α) (handler : M Unit) :
    f <$> Host.cleanup body handler = Host.cleanup (f <$> body) handler := by
  apply M.ext; intro e w
  rw [map_run]
  unfold Host.cleanup
  rw [map_run]
  rcases body e w with ⟨r,e',w'⟩
  cases r with
  | ok a => rfl
  | raised =>
    dsimp only
    rcases handler e' w' with ⟨r2,e2,w2⟩
    cases r2 <;> rfl
  | died => rfl

omit [Stop] in
/-- Two `with Core(...)` blocks followed by continuations agree when one body, on the handle
the block opens, is the other mapped by `g`, and the continuations agree through `g`. -/
theorem withCore_bind_congr {α β γ : Type} (r : Ref) (x : Ref → M α) (y : Ref → M β) (g : β → α)
    (k : α → M γ) (k' : β → M γ) (h : x r = g <$> y r) (hk : ∀ b, k (g b) = k' b) :
    (withCore r x >>= k) = (withCore r y >>= k') := by
  unfold withCore
  rw [h, ← map_cleanup]
  simp only [bind_assoc, bind_map_left, pure_bind, hk]

omit [Stop] in
/-- The same for a block whose result is mapped. -/
theorem withCore_map_congr {α β : Type} (r : Ref) (x : Ref → M α) (y : Ref → M β) (g : β → α)
    (h : x r = g <$> y r) : withCore r x = g <$> withCore r y := by
  unfold withCore
  rw [h, ← map_cleanup]
  simp only [map_bind,  bind_map_left, map_pure]

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
