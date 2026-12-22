import Python.Methods.EndpointLemmas
import Python.Methods.Controller_matches
import Python.Methods.provisionPair
import Python.Worlds
set_option autoImplicit false

/-!
Lemmas for the two sides of a handoff, `Endpoint.hand_over` and `Endpoint.take_over`: a step inside
`try: ... except BaseException: self._sweep(); raise`, comprehensions over a list, and the tests
that both bodies make.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
namespace Py
variable [Stop]

omit [Stop] in
/-- A step inside a re-raising `try`, followed by the rest, on both sides: the outcome of the
Python step may be cut to the locals `N` that the rest reads; the bodies agree through `g`, and
so do the continuations. -/
theorem cleanup_step_bind {β γ : Type} (r : Ref) (N : List String) (X : M Out) (Y : M β)
    (g : β → Out) (H : M Unit) (K : Out → M γ) (K' : β → M γ)
    (hN : ∀ o, K (Out.keep N o) = K o) (h : Out.keep N <$> X = g <$> Y)
    (hk : ∀ b, K (g b) = K' b) :
    (Host.cleanup (Endpoint.step r X) H >>= K) = (Host.cleanup (Endpoint.step r Y) H >>= K') := by
  have e : (Host.cleanup (Endpoint.step r X) H >>= K) =
      (Host.cleanup (Endpoint.step r (Out.keep N <$> X)) H >>= K) := by
    rw [step_map,← map_cleanup,bind_map_left]
    simp only [hN]
  rw [e,h,step_map,← map_cleanup,bind_map_left]
  exact congrArg _ (funext hk)

/-- The first statement of both sides, `with self._step(): record = self._record()`, and the rest
of the body for the record that it reads. -/
theorem exec_record (meth : Methods) (gens : Gens) (y : M Out) (L : Locals) (self : Ref)
    (f : List Val → M Val) (rest : List Stmt)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hs : L "self" = some (.obj (.ref self)))
    (hf : f [.obj (.ref self)] = enc <$> Sql.ask self Device.record) :
    exec meth gens y L none (.withGen "oem_pilot.Endpoint._step" [.name "self"]
        [.assign ["record"] (.leaf f [.name "self"])] :: rest) =
      (Endpoint.step self (Sql.ask self Device.record) >>= fun record =>
        exec meth gens y (L.set "record" (enc record)) none rest) := by
  simp [exec,execOne,evalE,evalL,lookupM,bindNames,hs,hf,hg,step_map,bind_map_left]

/-- `if e: raise ...`, and the rest of the body. -/
theorem exec_raise_if (meth : Methods) (gens : Gens) (y : M Out) (L : Locals) (e : Expr)
    (rest : List Stmt) (t : M Bool) (he : evalE meth L e = (fun b => Val.bool b) <$> t) :
    exec meth gens y L none (.if_ e [.raise_] [] :: rest) =
      (t >>= fun b => if b = true then raise else exec meth gens y L none rest) := by
  rw [exec,execOne,he]
  simp only [bind_map_left,bind_assoc]
  refine bind_ext fun b => ?_
  cases b <;> simp [exec,execOne]

/-- `if self.stream: with self._step(): if <test>: raise ...`, and the rest of the body. -/
theorem exec_check (meth : Methods) (gens : Gens) (y : M Out) (L : Locals) (self : Ref)
    (g f : List Val → M Val) (rest : List Stmt) (t : M Bool)
    (hg : ∀ r act, gens "oem_pilot.Endpoint._step" [.obj (.ref r)] act = Endpoint.step r act)
    (hs : L "self" = some (.obj (.ref self))) (h1 : g [] = pure (.bool true))
    (hf : f [.obj (.ref self)] = enc <$> t) :
    exec meth gens y L none (.if_ (.leaf g []) [.withGen "oem_pilot.Endpoint._step" [.name "self"]
        [.if_ (.leaf f [.name "self"]) [.raise_] []]] [] :: rest) =
      (Endpoint.step self (t >>= fun b => if b = true then raise else pure ()) >>= fun _ =>
        exec meth gens y L none rest) := by
  have hb : exec meth gens y L none [.if_ (.leaf f [.name "self"]) [.raise_] []] =
      (fun _ : Unit => Out.next L none) <$> (t >>= fun b => if b = true then raise else pure ()) := by
    rw [exec_raise_if meth gens y L _ [] t (by simp [evalE,evalL,lookupM,hs,hf]; rfl)]
    simp [exec]
  rw [exec,execOne]
  simp only [evalE,evalL,h1,pure_bind,test_bool,↓reduceIte]
  rw [exec,execOne]
  simp only [evalL,evalE,lookupM,hs,pure_bind,hg,hb,step_map,bind_map_left,bind_assoc,andThen_next]
  simp [exec]

omit [Stop] in
/-- A comprehension whose body gives an encoded value: the list of these values. -/
theorem mapM_enc {α β : Type} [Enc β] (f : α → M Val) (g : α → β) (h : ∀ a, f a = pure (enc (g a))) :
    ∀ xs : List α, xs.mapM f = pure ((xs.map g).map enc)
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons,h,mapM_enc f g h xs]

omit [Stop] in
/-- The field at `[19+4*i : 23+4*i]` of `text[8:]`, as the translation cuts it from `text`. -/
theorem slice_field (text : Bytes) (i : Nat) :
    slice (text.drop 8) (19+4*i) (23+4*i) = slice text (27+4*i) (31+4*i) := by
  simp only [slice,List.drop_drop]
  rw [show 8 + (19 + 4*i) = 27 + 4*i by omega,show 23 + 4*i - (19 + 4*i) = 31 + 4*i - (27 + 4*i) by omega]

theorem cmp_ne_nats (xs ys : List Nat) :
    cmpSem .ne (.list (xs.map enc)) (.list (ys.map enc)) = pure (decide (xs ≠ ys)) := by
  simp only [cmpSem,eqSem,eqSeq_enc eqSem_nat,Val.plain,Val.numBytes,plainSeq_enc,numBytesSeq_enc,Bool.and_self,Bool.not_false,↓reduceIte]
  by_cases h : xs = ys <;> simp [h]

theorem cmp_isNot_handover (h : Handover) : cmpSem .isNot (enc h) .none = pure true := rfl

omit [Stop] in
/-- An attribute read once more later on gives the value read first, as long as the world in
between is left as it was: two continuations that agree on the worlds where the attribute has
the value `a` agree after the first read. -/
theorem attr_bind_eqOn {α β : Type} (r : Ref) (f : Handle → α) (F G : α → M β)
    (h : ∀ a, EqOn (fun w => ∀ e, attr r f e w = (.ok a,e,w)) (F a) (G a)) :
    (attr r f >>= F) = (attr r f >>= G) := by
  funext e w
  rw [bind_run,bind_run]
  exact h _ _ _ fun _ => rfl

omit [Stop] in
theorem eqOn_attr_again {α β : Type} (r : Ref) (f : Handle → α) (a : α) (F : α → M β) (m : M β)
    (h : F a = m) : EqOn (fun w => ∀ e, attr r f e w = (.ok a,e,w)) (attr r f >>= F) m := by
  intro e w hw
  rw [bind_run,hw e,← h]

omit [Stop] in
/-- An attribute whose value makes no difference need not be read. -/
theorem attr_const {α β : Type} (r : Ref) (f : Handle → α) (F : α → M β) (m : M β)
    (h : ∀ a, F a = m) : (attr r f >>= F) = m := by
  funext e w
  rw [bind_run,← h (f (w.handle r))]
  rfl

omit [Stop] in
theorem still_successor (r : Ref) : Still (Endpoint.successor r) := by
  unfold Endpoint.successor nextLabel
  exact still_bind (still_attr _ _) fun _ => still_bind (still_attr _ _) fun _ =>
    still_ite _ still_raise (still_bind (still_attr _ _) fun _ =>
      still_ite _ (still_pure _) still_raise)

omit [Stop] in
theorem still_mapEach {α β : Type} (f : α → M β) (h : ∀ a, Still (f a)) :
    ∀ xs, Still (mapEach f xs)
  | [] => still_pure _
  | x :: xs => still_bind (h x) fun _ => still_bind (still_mapEach f h xs) fun _ => still_pure _

omit [Stop] in
theorem slice_zero (b : Bytes) (n : Nat) : slice b 0 n = b.take n := by simp [slice]

/-- A value that is not a handle cannot be read as one. -/
theorem decM_not_ref (v : Val) (h : ¬ ∃ r : Ref, v = .obj (.ref r)) : (decM v : M Ref) = bad := by
  cases v <;> (try cases ‹Obj›) <;> first | rfl | exact absurd ⟨_, rfl⟩ h

theorem cmp_isNot_none : cmpSem .isNot .none .none = pure false := rfl

/-- `names != [8, 9, 10]`. -/
theorem cmp_ne_roots (xs : List Nat) :
    cmpSem .ne (.list (xs.map enc)) (.list [enc (8 : Nat), enc (9 : Nat), enc (10 : Nat)]) =
      pure (decide (xs ≠ [8,9,10])) := cmp_ne_nats xs [8,9,10]

/-- `xs[:n]` on a list. -/
theorem slice_list_to {α : Type} [Enc α] (xs : List α) (n : Nat) :
    sliceSem (.list (xs.map enc)) .none (enc n) = pure (.list ((xs.take n).map enc)) := by
  simp only [sliceSem,sliceBound,enc_nat_def,natCast_lt_zero,↓reduceIte,pure_bind,Int.toNat_natCast,
    List.length_map,Nat.sub_zero,List.drop_zero,← List.map_take]
  by_cases h : n ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),List.take_length,List.take_of_length_le (by omega)]

/-- The loop that spends the keys of a handoff, `for name[, _] in xs: self._take_chunk(name,
purpose="ticket")`, and the rest: the loop changes no local but the names it binds. -/
theorem loop_take {α β : Type} [Enc α] (meth : Methods) (gens : Gens) (y : M Out) (self : Ref)
    (ns : List String) (key : α → Nat)
    (hb : ∀ (loc : Locals) (a : α), ∃ loc1, bindNames loc ns (enc a) = pure loc1 ∧
      loc1 "name" = some (enc (key a)) ∧ ∀ x, x ∉ ns → loc1 x = loc x)
    (hself : "self" ∉ ns)
    (hc : ∀ (s : Ref) (k : Nat), meth "Endpoint.takeChunk" [.obj (.ref s), enc k, .str "ticket"] =
      enc <$> Endpoint.takeChunk s k .ticket)
    (f : Unit → Nat → M Unit) (hf : ∀ u k, f u k = (fun _ => ()) <$> Endpoint.takeChunk self k .ticket)
    (L : Locals) (hL : L "self" = some (.obj (.ref self))) (xs : List α) (K : Out → M β)
    (K' : Unit → M β) (hK : ∀ loc : Locals, (∀ x, x ∉ ns → loc x = L x) → K (.next loc none) = K' ()) :
    (loop meth gens y ns [.expr (.call "Endpoint.takeChunk" [.name "self", .name "name",
        .const (.str "ticket")])] L none (xs.map enc) >>= K) = (each f () (xs.map key) >>= K') := by
  have he : ∀ (ys : List α) (u : Unit), each f u (ys.map key) = each (fun u a => f u (key a)) u ys := by
    intro ys
    induction ys with
    | nil => intro u; rfl
    | cons z zs ih => intro u; simp only [List.map_cons,each,ih]
  rw [he]
  refine loop_each meth gens y ns _ _ (fun (_ : Unit) (loc : Locals) => ∀ x, x ∉ ns → loc x = L x)
    ?_ xs () L K K' (fun _ loc h => hK loc h) (fun _ _ => rfl)
  intro _ loc a k k' h hk
  obtain ⟨loc1,h1,h2,h3⟩ := hb loc a
  rw [h1,pure_bind,hf]
  have hs : loc1 "self" = some (.obj (.ref self)) := by rw [h3 _ hself,h _ hself,hL]
  simp only [exec,execOne,evalE,evalL,lookupM,hs,h2,pure_bind,hc,bind_map_left,bind_assoc,
    andThen_next]
  refine bind_ext fun _ => hk () loc1 fun x hx => ?_
  rw [h3 x hx,h x hx]

/-- `loop_take` for a list of names. -/
theorem loop_take_names {β : Type} (meth : Methods) (gens : Gens) (y : M Out) (self : Ref)
    (hc : ∀ (s : Ref) (k : Nat), meth "Endpoint.takeChunk" [.obj (.ref s), enc k, .str "ticket"] =
      enc <$> Endpoint.takeChunk s k .ticket)
    (f : Unit → Nat → M Unit) (hf : ∀ u k, f u k = (fun _ => ()) <$> Endpoint.takeChunk self k .ticket)
    (L : Locals) (hL : L "self" = some (.obj (.ref self))) (names : List Nat) (K : Out → M β)
    (K' : Unit → M β)
    (hK : ∀ loc : Locals, (∀ x, x ∉ ["name"] → loc x = L x) → K (.next loc none) = K' ()) :
    (loop meth gens y ["name"] [.expr (.call "Endpoint.takeChunk" [.name "self", .name "name",
        .const (.str "ticket")])] L none (names.map enc) >>= K) = (each f () names >>= K') := by
  have h := loop_take meth gens y self ["name"] (fun x : Nat => x)
    (fun loc a => ⟨loc.set "name" (enc a),rfl,by simp [Locals.set],
      fun x hx => by simp at hx; simp [Locals.set,hx]⟩)
    (by decide) hc f hf L hL names K K' hK
  simpa using h

end Py
end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
