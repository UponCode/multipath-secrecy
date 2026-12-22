import BCRun.Block

set_option autoImplicit false

/-! A statement does not change the entry of the environment for a name that is not a plain local variable: such a name is
bound to a cell, and an assignment writes into the cell. A handler for `BaseException` can therefore read `self` whatever the
protected part has done. -/
namespace PyBC
section
variable {X S A B : Type} {x : Name}

/-- The computation leaves the entry of `x` as it is, however it ends. -/
def Keeps (x : Name) (m : SM X S A) : Prop := ∀ L s r L' s', m L s = some (r, L', s') → L' x = L x

theorem Keeps.pure (a : A) : Keeps x (Pure.pure a : SM X S A) := by
  intro L s r L' s' h
  injection h with h; injection h with _ h; injection h with h _; rw [h]
theorem Keeps.bind {m : SM X S A} {f : A → SM X S B} (hm : Keeps x m) (hf : ∀ a, Keeps x (f a)) : Keeps x (m >>= f) := by
  intro L s r L' s' h
  simp only [Bind.bind] at h
  rcases hc : m L s with _ | ⟨e | a, L1, s1⟩ <;> rw [hc] at h
  · exact nomatch h
  · injection h with h; injection h with _ h; injection h with h _; rw [← h]; exact hm _ _ _ _ _ hc
  · exact (hf a _ _ _ _ _ h).trans (hm _ _ _ _ _ hc)
theorem Keeps.lift (m : PyBC.Env X → EM X S A) : Keeps x (lift m) := by
  intro L s r L' s' h
  simp only [PyBC.lift] at h
  rcases hc : m L s with _ | ⟨e, s1⟩ <;> rw [hc] at h
  · exact nomatch h
  · injection h with h; injection h with _ h; injection h with h _; rw [h]
theorem Keeps.stop : Keeps x (SM.stop : SM X S A) := fun _ _ _ _ _ h => nomatch h
theorem Keeps.throw (e : Val X) : Keeps x (SM.throw e : SM X S A) := by
  intro L s r L' s' h
  injection h with h; injection h with _ h; injection h with h _; rw [h]
theorem Keeps.ite {c : Prop} [Decidable c] {m m' : SM X S A} (h : Keeps x m) (h' : Keeps x m') : Keeps x (if c then m else m') := by
  split
  · exact h
  · exact h'

variable (O : Ops X S) {sc : Scope} (hx : sc.kind x ≠ .fast)
include hx

theorem bindName_keeps (z : Name) (v : Option (Val X)) (cur : Option (Val X)) : Keeps x (O.bindName sc z v cur) := by
  intro L s r L' s' h
  unfold Ops.bindName at h
  split at h
  · rename_i hz
    injection h with h; injection h with _ h; injection h with h _
    subst h
    unfold Env.set
    split
    · rename_i e; subst e; exact absurd hz hx
    · rfl
  · split at h
    · injection h with h; injection h with _ h; injection h with h _; rw [h]
    · exact Keeps.lift (x := x) _ _ _ _ _ _ h
  · exact nomatch h

omit hx in
theorem loop_keeps (cur : Option (Val X)) (it : Val X) {body : Val X → SM X S (Flow X)} (h : ∀ v, Keeps x (body v)) :
    ∀ n, Keeps x (O.loop cur it body n)
  | 0 => .stop
  | n + 1 => by
    unfold Ops.loop
    refine .bind (.lift _) ?_
    rintro (_ | v)
    · exact .pure _
    refine .bind (h v) ?_
    rintro (_ | r)
    · exact loop_keeps cur it h n
    · exact .pure _

omit hx in
theorem withExit_keeps (cur : Option (Val X)) (y : Val X) {m : SM X S (Flow X)} (h : Keeps x m) : Keeps x (O.withExit cur y m) := by
  intro L s r L' s' k
  unfold Ops.withExit at k
  rcases hc : m L s with _ | ⟨e | a, L1, s1⟩ <;> rw [hc] at k
  · exact nomatch k
  · exact (Keeps.bind (.lift _) (fun _ => .bind (.lift _) fun _ => .ite (.pure _) (.throw _)) _ _ _ _ _ k).trans (h _ _ _ _ _ hc)
  · exact (Keeps.bind (.lift _) (fun _ => .pure _) _ _ _ _ _ k).trans (h _ _ _ _ _ hc)

theorem bindFor_keeps (z : Name) (e : Val X) {m : SM X S (Flow X)} (h : Keeps x m) : Keeps x (O.bindFor sc z e m) := by
  unfold Ops.bindFor
  split
  · rename_i hz
    refine .bind (bindName_keeps O hx z _ _) fun _ L s r L' s' k => ?_
    rcases hc : m L s with _ | ⟨e, L1, s1⟩ <;> rw [hc] at k
    · exact nomatch k
    · injection k with k; injection k with _ k; injection k with k _
      subst k
      unfold Env.set
      split
      · rename_i e; subst e; exact absurd hz hx
      · exact h _ _ _ _ _ hc
  · exact .stop

omit hx in
theorem tryExcept_keeps {m : SM X S (Flow X)} {h : Val X → SM X S (Flow X)} {els : SM X S (Flow X)} (h1 : Keeps x m)
    (h2 : ∀ e, Keeps x (h e)) (h3 : Keeps x els) : Keeps x (tryExcept m h els) := by
  intro L s r L' s' k
  unfold tryExcept at k
  rcases hc : m L s with _ | ⟨e | _ | v, L1, s1⟩ <;> rw [hc] at k
  · exact nomatch k
  · exact (h2 e _ _ _ _ _ k).trans (h1 _ _ _ _ _ hc)
  · exact (h3 _ _ _ _ _ k).trans (h1 _ _ _ _ _ hc)
  · injection k with k; injection k with _ k; injection k with k _
    subst k; exact h1 _ _ _ _ _ hc

omit hx in
theorem noRet_keeps {m : SM X S (Flow X)} (h : Keeps x m) : Keeps x (noRet m) :=
  .bind h fun
    | .go => .pure _
    | .ret _ => .stop

omit hx in
theorem tryFinally_keeps (cur : Option (Val X)) {m : SM X S (Flow X)} {fin : Option (Val X) → SM X S (Flow X)} (h : Keeps x m)
    (hf : ∀ c, Keeps x (fin c)) : Keeps x (tryFinally cur m fin) := by
  intro L s r L' s' k
  unfold tryFinally at k
  rcases hc : noRet m L s with _ | ⟨e | a, L1, s1⟩ <;> rw [hc] at k
  · exact nomatch k
  · exact (Keeps.bind (noRet_keeps (hf _)) (fun _ => .throw _) _ _ _ _ _ k).trans (noRet_keeps h _ _ _ _ _ hc)
  · exact (noRet_keeps (hf _) _ _ _ _ _ k).trans (noRet_keeps h _ _ _ _ _ hc)

end

section
variable {X S A B : Type} {x : Name} (O : Ops X S) {sc : Scope} (n : Nat)

mutual
theorem store_keeps (hx : sc.kind x ≠ .fast) : ∀ (t : Expr) (v : Val X) (cur : Option (Val X)), Keeps x (store O n sc t v cur)
  | .name z, v, cur => by unfold store; exact bindName_keeps O hx _ _ _
  | .attr e a, v, cur => by unfold store; exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
  | .subscript e i, v, cur => by
    cases i <;> unfold store <;>
      first | exact .stop | exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
  | .tuple es, v, cur => by unfold store; exact .bind (.lift _) fun _ => storeAll_keeps hx es _ _ _
  | .starred e, v, cur => by unfold store; exact store_keeps hx e v cur
  | .const _, _, _ | .slice _ _, _, _ | .binop _ _ _, _, _ | .not _, _, _ | .boolop _ _, _, _ | .compare _ _ _, _, _
  | .call _ _ _ _, _, _ | .ifExp _ _ _, _, _ | .list _, _, _ | .set _, _, _ | .dict _, _, _ | .joined _, _, _
  | .formatted _ _, _, _ | .comp _ _ _, _, _ | .genexp _ _ _, _, _ | .yield _, _, _ | .absent, _, _ => by unfold store; exact .stop
theorem storeAll_keeps (hx : sc.kind x ≠ .fast) : ∀ (ts : Exprs) (f : Nat → Val X) (i : Nat) (cur : Option (Val X)), Keeps x (storeAll O n sc ts f i cur)
  | .nil, _, _, _ => by unfold storeAll; exact .pure _
  | .cons t ts, f, i, cur => by unfold storeAll; exact .bind (store_keeps hx t _ _) fun _ => storeAll_keeps hx ts _ _ _
end

theorem storeEach_keeps (hx : sc.kind x ≠ .fast) (v : Val X) (cur : Option (Val X)) : ∀ ts, Keeps x (storeEach O n sc v cur ts)
  | .nil => by unfold storeEach; exact .pure _
  | .cons t ts => by unfold storeEach; exact .bind (store_keeps O n hx t _ _) fun _ => storeEach_keeps hx v cur ts

mutual
theorem evalS_keeps (hx : sc.kind x ≠ .fast) : ∀ (t : Stmt) (cur : Option (Val X)), Keeps x (evalS O n sc t cur)
  | .expr e, cur => by unfold evalS; exact .bind (.lift _) fun _ => .pure _
  | .assign ts e, cur => by unfold evalS; exact .bind (.lift _) fun _ => .bind (storeEach_keeps O n hx _ _ _) fun _ => .pure _
  | .aug t o e, cur => by
    cases t <;> unfold evalS <;> first
      | exact .stop
      | exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (bindName_keeps O hx _ _ _) fun _ => .pure _
      | exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .pure _
  | .ite c a b, cur => by unfold evalS; exact .bind (.lift _) fun _ => .ite (evalSs_keeps hx a cur) (evalSs_keeps hx b cur)
  | .forIn t it body, cur => by
    unfold evalS
    exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => loop_keeps O _ _ (fun _ => .bind (store_keeps O n hx t _ _) fun _ => evalSs_keeps hx body cur) _
  | .with_ items body, cur => by unfold evalS; exact evalWith_keeps hx items _ (evalSs_keeps hx body cur) cur
  | .try_ body hs orelse fin, cur => by
    have inner : Keeps x (match hs with
        | .nil => evalSs O n sc body cur
        | hs => tryExcept (evalSs O n sc body cur) (fun e => evalHs O n sc hs e) (evalSs O n sc orelse cur) : SM X S (Flow X)) := by
      split
      · exact evalSs_keeps hx body cur
      · exact tryExcept_keeps (evalSs_keeps hx body cur) (fun e => evalHs_keeps hx _ e) (evalSs_keeps hx orelse cur)
    unfold evalS
    dsimp only
    split
    · exact inner
    · exact tryFinally_keeps _ inner fun c => evalSs_keeps hx _ c
  | .raise e c, cur => by
    cases e <;> cases c <;> unfold evalS <;> first
      | (split <;> first | exact .throw _ | exact .lift _)
      | exact .bind (.lift _) fun _ => .lift _
      | exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .lift _
  | .ret e, cur => by unfold evalS; exact .bind (.lift _) fun _ => .pure _
  | .pass, cur => by unfold evalS; exact .pure _
  | .def_ id z ps ds body, cur => by
    unfold evalS
    refine .bind ?_ fun _ => .bind (bindName_keeps O hx _ _ _) fun _ => .pure _
    split
    · exact .lift _
    · exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .lift _
/-- **A block of statements keeps the entry of a name that is not a plain local variable.** -/
theorem evalSs_keeps (hx : sc.kind x ≠ .fast) : ∀ (ts : Stmts) (cur : Option (Val X)), Keeps x (evalSs O n sc ts cur)
  | .nil, cur => by unfold evalSs; exact .pure _
  | .cons t ts, cur => by
    unfold evalSs
    refine .bind (evalS_keeps hx t cur) ?_
    rintro (_ | v)
    · exact evalSs_keeps hx ts cur
    · exact .pure _
theorem evalWith_keeps (hx : sc.kind x ≠ .fast) : ∀ (is : Items) (body : SM X S (Flow X)), Keeps x body → ∀ cur, Keeps x (evalWith O n sc is body cur)
  | .nil, body, h, cur => by unfold evalWith; exact h
  | .cons c t rest, body, h, cur => by
    unfold evalWith
    refine .bind (.lift _) fun _ => .bind (.lift _) fun ⟨_, _⟩ => withExit_keeps O _ _ (.bind ?_ fun _ => evalWith_keeps hx rest body h cur)
    split
    · exact .pure _
    · exact store_keeps O n hx _ _ _
theorem evalHs_keeps (hx : sc.kind x ≠ .fast) : ∀ (hs : Handlers) (e : Val X), Keeps x (evalHs O n sc hs e)
  | .nil, e => by unfold evalHs; exact .throw _
  | .cons t z body rest, e => by
    unfold evalHs
    refine .bind ?_ fun _ => .ite ?_ (evalHs_keeps hx rest e)
    · split
      · exact .pure _
      · exact .bind (.lift _) fun _ => .lift _
    · split
      · exact noRet_keeps (evalSs_keeps hx body _)
      · exact bindFor_keeps O hx _ _ (noRet_keeps (evalSs_keeps hx body _))
end
end
end PyBC

namespace BCRun
open PyBC
open Retry.Renewal.Onward.Lifetime.Transition.Stream
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (World Part)

/-- What a piece leaves, and that it has kept the entry of `x`. -/
theorem EndsL.keeps {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop} {x : Name}
    {m : SM Obj St (Flow Obj)} {L : PyBC.Env Obj} {s : St} (hk : Keeps x m) (h : Done (EndsL q txns t w u K E) (m L s)) :
    Done (EndsL q txns t w u (fun o fl L' s' w' => K o fl L' s' w' ∧ L' x = L x) (fun L' s' w' => E L' s' w' ∧ L' x = L x)) (m L s) := by
  obtain ⟨⟨r, L', s'⟩, ho, h⟩ := h
  have hl := hk _ _ _ _ _ ho
  refine ⟨_, ho, ?_⟩
  exact h.imp (fun _ _ _ _ k => ⟨k, hl⟩) (fun _ _ k => ⟨k, hl⟩)

/-- A block of one statement: nothing follows. -/
theorem Done.thenNil {α : Type} {q : Prop} {txns : List (Nat × Part × World)} {t : HM α} {w : World} {u : Supply}
    {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}
    {o : RS (Flow Obj)} {k : PyBC.Env Obj → St → RS (Flow Obj)} (h : Done (EndsL q txns t w u K E) o)
    (hk : ∀ L s, k L s = some (.ok .go, L, s)) : Done (EndsL q txns t w u K E) (thenS o (next k)) := by
  obtain ⟨⟨r, L, s⟩, rfl, h⟩ := h
  rcases r with v | _ | v
  · exact ⟨_, rfl, h⟩
  · exact ⟨_, hk L s, h⟩
  · exact ⟨_, rfl, h⟩
end BCRun
