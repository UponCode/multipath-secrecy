import BCRun.Facts

set_option autoImplicit false

/-!
The machine with primitives that can leave the meaning of the model.

- `Frozen`: primitives that do not change a state; then no instruction changes it.
- `Near`: two sets of primitives with equal results, except where the first one gives a `Bad` state, which no
  primitive changes. Then the machines are in equal configurations, or the first one is in a bad one (`Near.step`).
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

/-! ### One instruction -/

section
variable {S A : Type}

/-- A property of the state in the result of an instruction. -/
def _root_.PyBC.Act.All (st : A → S) (P : S → Prop) : Act A Obj S → Prop
  | .next a => P (st a)
  | .jump a => P (st a)
  | .exc _ a => P (st a)
  | .ret _ s => P s
  | .stuck => True

theorem _root_.PyBC.Act.All.imp {st : A → S} {P Q : S → Prop} {a : Act A Obj S} (h : a.All st P) (k : ∀ s, P s → Q s) :
    a.All st Q := by cases a <;> first | trivial | exact k _ h

/-- The primitives leave the state `s` as it is. -/
structure Frozen (O : Ops Obj S) (s : S) : Prop where
  op : ∀ o vs cur, (O.op o vs cur s).2 = s
  test : ∀ t vs cur, (O.test t vs cur s).2 = s
  next : ∀ v cur, (O.next v cur s).2 = s
  method : ∀ a v cur, (O.method a v cur s).2 = s
  enter : ∀ v cur, (O.enter v cur s).2 = s
  unpack : ∀ n a v cur, (O.unpack n a v cur s).2 = s
  newCell : ∀ v, (O.newCell v s).2 = s
  cellSet : ∀ c v, O.cellSet c v s = s

variable {O : Ops Obj S} {s : S}

theorem Frozen.opc (h : Frozen O s) (o : Op) (vs : List V) (cur : Option V) : (O.opc o vs cur s).2 = s := by
  unfold Ops.opc
  repeat' split
  all_goals first | rfl | exact h.op _ _ _
theorem Frozen.truthOf (h : Frozen O s) (v : V) (cur : Option V) : (O.truthOf v cur s).2 = s := by
  unfold Ops.truthOf
  repeat' split
  all_goals first | rfl | exact h.test _ _ _
theorem Frozen.unpackOf (h : Frozen O s) (n : Nat) (a : Option Nat) (v : V) (cur : Option V) :
    (O.unpackOf n a v cur s).2 = s := by
  unfold Ops.unpackOf
  repeat' split
  all_goals first | rfl | exact h.unpack _ _ _ _

theorem push_all (P : S → Prop) (r : List (Item Obj)) (cur : Option V) (o : Except V V × S) (h : P o.2) :
    (push r cur o).All PData.s P := by rcases o with ⟨_ | _, _⟩ <;> exact h
theorem drop_all (P : S → Prop) (r : List (Item Obj)) (cur : Option V) (o : Except V V × S) (h : P o.2) :
    (PyBC.drop r cur o).All PData.s P := by rcases o with ⟨_ | _, _⟩ <;> exact h
theorem fail_all (P : S → Prop) (mk : S → A) (st : A → S) (hm : ∀ s, st (mk s) = s) (o : Except V V × S) (h : P o.2) :
    (fail mk o).All st P := by
  rcases o with ⟨_ | _, _⟩ <;> (show P _; rw [hm]; exact h)

/-- The state behind a primitive whose result is known. -/
theorem same_of {B : Type} {o : B × S} {b : B} {t : S} (h : o.2 = s) (e : o = (b, t)) : t = s := by
  rw [e] at h; exact h

theorem Frozen.pexec (h : Frozen O s) (m : PMic) (p : PData Obj S) (hp : p.s = s) :
    (pexec O m p).All PData.s (· = s) := by
  obtain ⟨stk, cur, s'⟩ := p
  subst hp
  cases m <;> unfold PyBC.pexec
  all_goals repeat' split
  all_goals first
    | trivial
    | (injections; subst_vars; first
        | trivial
        | rfl
        | exact push_all _ _ _ _ (h.opc _ _ _)
        | exact drop_all _ _ _ _ (h.opc _ _ _)
        | exact fail_all _ _ _ (fun _ => rfl) _ (h.opc _ _ _)
        | exact same_of (h.method _ _ _) ‹_›
        | exact same_of (h.test _ _ _) ‹_›
        | exact same_of (h.truthOf _ _) ‹_›
        | exact same_of (h.unpackOf _ _ _ _) ‹_›
        | exact same_of (h.next _ _) ‹_›
        | exact same_of (h.enter _ _) ‹_›)

theorem withL_all {P : S → Prop} {a : Act (PData Obj S) Obj S} (L : Nat → Option V) (h : a.All PData.s P) :
    (a.withL L).All Data.s P := by cases a <;> exact h

theorem Frozen.lexec (h : Frozen O s) (nm : Nat → Name) (m : LMic) (x : Nat) (d : Data Obj S) (hd : d.s = s) :
    (lexec O nm m x d).All Data.s (· = s) := by
  obtain ⟨stk, L, cur, s'⟩ := d
  subst hd
  cases m <;> unfold PyBC.lexec
  all_goals repeat' split
  all_goals first
    | trivial
    | (injections; subst_vars; first
        | trivial
        | rfl
        | exact fail_all _ _ _ (fun _ => rfl) _ (h.opc _ _ _)
        | exact h.cellSet _ _
        | exact h.newCell _)

theorem Frozen.execs (h : Frozen O s) (nm : Nat → Name) (ms : List Mic) (d : Data Obj S) (hd : d.s = s) :
    (execs O nm ms d).All Data.s (· = s) := by
  have one : ∀ (m : Mic) (d : Data Obj S), d.s = s → (exec O nm m d).All Data.s (· = s) := by
    intro m d hd
    cases m with
    | pur m => exact withL_all _ (h.pexec m _ hd)
    | loc a x => exact h.lexec nm a x d hd
  induction ms generalizing d with
  | nil => exact hd
  | cons m ms ih =>
    cases ms with
    | nil => exact one m d hd
    | cons m' ms =>
      have := one m d hd
      unfold PyBC.execs
      generalize exec O nm m d = r at this ⊢
      rcases r with d' | _ | _ | _ | _
      · exact ih d' this
      · trivial
      · exact this
      · exact this
      · trivial

/-- The state of a configuration. -/
def _root_.PyBC.Cfg.All (P : S → Prop) : Cfg Nat Obj S → Prop
  | .run _ d => P d.s
  | .done _ s => P s
  | .stuck => True

theorem _root_.PyBC.Cfg.All.imp {P Q : S → Prop} {r : Cfg Nat Obj S} (h : r.All P) (k : ∀ s, P s → Q s) : r.All Q := by
  cases r <;> first | trivial | exact k _ h

theorem cfg_all {P : S → Prop} {a : Act (Data Obj S) Obj S} (h : a.All Data.s P) (nxt tgt : Nat) (hd : Option Hd) :
    (a.cfg nxt id tgt hd).All P := by
  cases a with
  | next | jump | ret => exact h
  | stuck => trivial
  | exc e d =>
    show (unwind id hd e d).All P
    unfold unwind
    repeat' split
    all_goals first | exact h | trivial

theorem Frozen.step (h : Frozen O s) (c : Code) (r : Cfg Nat Obj S) (hr : r.All (· = s)) :
    (c.step O r).All (· = s) := by
  cases r with
  | run pc d =>
    unfold Code.step
    dsimp only
    split
    · trivial
    · exact cfg_all (h.execs _ _ d hr) _ _ _
  | done | stuck => exact hr

/-! ### Two sets of primitives that differ only where the first one has left the meaning -/

/-- `op2` and `enter2` give the results of `O`, or the state of `O` is `Bad`, which is never left again. -/
structure Near (O : Ops Obj S) (op2 : Op → List V → Option V → S → Except V V × S)
    (enter2 : V → Option V → S → Except V (V × V) × S) (Bad : S → Prop) : Prop where
  op : ∀ o vs cur s, O.op o vs cur s = op2 o vs cur s ∨ Bad (O.op o vs cur s).2
  enter : ∀ v cur s, O.enter v cur s = enter2 v cur s ∨ Bad (O.enter v cur s).2
  stays : ∀ s, Bad s → Frozen O s

section
variable {op2 : Op → List V → Option V → S → Except V V × S} {enter2 : V → Option V → S → Except V (V × V) × S}
  {Bad : S → Prop}

theorem Near.opc (h : Near O op2 enter2 Bad) (o : Op) (vs : List V) (cur : Option V) (s : S) :
    O.opc o vs cur s = ({O with op := op2, enter := enter2} : Ops Obj S).opc o vs cur s ∨ Bad (O.opc o vs cur s).2 := by
  unfold Ops.opc
  repeat' split
  all_goals first | exact .inl rfl | exact h.op _ _ _ _

/-- Equal results, or the first state is bad. -/
theorem or_map {α β : Type} {x y : α} {P : α → Prop} {Q : β → Prop} (f : α → β) (h : x = y ∨ P x)
    (k : P x → Q (f x)) : f x = f y ∨ Q (f x) := h.elim (fun e => .inl (congrArg f e)) fun b => .inr (k b)

theorem Near.pexec (h : Near O op2 enter2 Bad) (m : PMic) (p : PData Obj S) :
    pexec O m p = pexec {O with op := op2, enter := enter2} m p ∨ (pexec O m p).All PData.s Bad := by
  obtain ⟨stk, cur, s⟩ := p
  have hp : ∀ r o vs s, push r cur (O.opc o vs cur s) =
      push r cur (({O with op := op2, enter := enter2} : Ops Obj S).opc o vs cur s) ∨
      (push r cur (O.opc o vs cur s)).All PData.s Bad := fun r o vs s =>
    or_map (P := fun o => Bad o.2) (push r cur) (h.opc o vs cur s) (push_all _ _ _ _)
  have hd : ∀ r o vs s, PyBC.drop r cur (O.opc o vs cur s) =
      PyBC.drop r cur (({O with op := op2, enter := enter2} : Ops Obj S).opc o vs cur s) ∨
      (PyBC.drop r cur (O.opc o vs cur s)).All PData.s Bad := fun r o vs s =>
    or_map (P := fun o => Bad o.2) (PyBC.drop r cur) (h.opc o vs cur s) (drop_all _ _ _ _)
  cases m with
  | op o n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact .inl rfl
    · exact hp _ _ _ _
  | eff o n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact .inl rfl
    · exact hd _ _ _ _
  | into o n i =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact .inl rfl
    · dsimp only
      rcases r[i]? with _ | _ | _ | _ | _ <;> first | exact .inl rfl | exact hd _ _ _ _
  | keyMap n =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact .inl rfl
    rename_i v
    cases v with
    | tup ks =>
      dsimp only [PyBC.pexec]
      rcases takeVals n st with _ | ⟨vs, r⟩
      · exact .inl rfl
      · dsimp only
        split
        · exact hp _ _ _ _
        · exact .inl rfl
    | _ => exact .inl rfl
  | call n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, _ | ⟨it, _ | ⟨_ | _ | _ | _, r⟩⟩⟩
    any_goals exact .inl rfl
    dsimp only
    rcases selfArgs it with _ | w
    · exact .inl rfl
    · exact hp _ _ _ _
  | callKw n =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact .inl rfl
    rename_i v
    cases v with
    | tup ks =>
      dsimp only [PyBC.pexec]
      rcases takeVals n st with _ | ⟨vs, _ | ⟨it, _ | ⟨_ | _ | _ | _, r⟩⟩⟩
      any_goals exact .inl rfl
      dsimp only
      rcases selfArgs it with _ | w
      · exact .inl rfl
      · exact hp _ _ _ _
    | _ => exact .inl rfl
  | callEx kw =>
    cases kw
    · rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩
      any_goals exact .inl rfl
      exact hp _ _ _ _
    · rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩⟩
      any_goals exact .inl rfl
      exact hp _ _ _ _
  | exitExc =>
    rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩⟩
    any_goals exact .inl rfl
    exact hp _ _ _ _
  | enter =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact .inl rfl
    rename_i v
    dsimp only [PyBC.pexec]
    rcases h.enter v cur s with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize O.enter v cur s = o at b ⊢
      rcases o with ⟨_ | ⟨_, _⟩, _⟩ <;> exact b
  | raise n =>
    have go : ∀ O' : Ops Obj S, (n = 0 → cur = none) → PyBC.pexec O' (.raise n) ⟨stk, cur, s⟩ =
        match takeVals n stk with
        | some (vs, r) => fail (fun s => ⟨r, cur, s⟩) (O'.opc .raise vs cur s)
        | none => .stuck := by
      intro O' hn
      cases n with
      | zero => rw [hn rfl]; simp only [PyBC.pexec]; rcases takeVals 0 stk with _ | ⟨_, _⟩ <;> rfl
      | succ n => simp only [PyBC.pexec]; rcases takeVals (n + 1) stk with _ | ⟨_, _⟩ <;> rfl
    by_cases hn : n = 0 → cur = none
    · rw [go _ hn, go _ hn]
      rcases takeVals n stk with _ | ⟨vs, r⟩
      · exact .inl rfl
      · exact or_map (P := fun o => Bad o.2) (fail _) (h.opc _ _ _ _) (fail_all _ _ _ (fun _ => rfl) _)
    · cases n with
      | zero => cases cur with
        | none => exact absurd (fun _ => rfl) hn
        | some => rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact .inl rfl
      | succ => exact absurd (fun x => nomatch x) hn
  | not | pjump b =>
    rcases stk with _ | ⟨v | _ | _ | _, _⟩
    any_goals exact .inl rfl
    cases v with
    | lit c => cases c <;> exact .inl rfl
    | _ => exact .inl rfl
  | reraise n => cases n <;> rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact .inl rfl
  | _ =>
    first
      | exact .inl rfl
      | rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _⟩⟩ <;> exact .inl rfl

theorem Near.lexec (h : Near O op2 enter2 Bad) (nm : Nat → Name) (m : LMic) (x : Nat) (d : Data Obj S) :
    lexec O nm m x d = lexec {O with op := op2, enter := enter2} nm m x d ∨ (lexec O nm m x d).All Data.s Bad := by
  obtain ⟨stk, L, cur, s⟩ := d
  have hf : ∀ (mk : S → Data Obj S), (∀ s, (mk s).s = s) → fail mk (O.opc (.unbound (nm x)) [] cur s) =
      fail mk (({O with op := op2, enter := enter2} : Ops Obj S).opc (.unbound (nm x)) [] cur s) ∨
      (fail mk (O.opc (.unbound (nm x)) [] cur s)).All Data.s Bad := fun mk hm =>
    or_map (P := fun o => Bad o.2) (fail mk) (h.opc _ _ _ _) (fail_all _ _ _ hm _)
  cases m with
  | fastChk | del =>
    dsimp only [PyBC.lexec]
    rcases L x with _ | v
    · exact hf _ fun _ => rfl
    · exact .inl rfl
  | deref =>
    dsimp only [PyBC.lexec]
    rcases L x with _ | c
    · exact .inl rfl
    · dsimp only
      rcases O.cellGet c s with _ | v
      · exact hf _ fun _ => rfl
      · exact .inl rfl
  | derefChk =>
    dsimp only [PyBC.lexec]
    rcases L x with _ | c
    · exact hf _ fun _ => rfl
    · dsimp only
      rcases O.cellGet c s with _ | v
      · exact hf _ fun _ => rfl
      · exact .inl rfl
  | setDerefChk =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact .inl rfl
    dsimp only [PyBC.lexec]
    rcases L x with _ | c
    · exact hf _ fun _ => rfl
    · exact .inl rfl
  | _ =>
    first
      | exact .inl rfl
      | rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact .inl rfl

theorem Near.execs (h : Near O op2 enter2 Bad) (nm : Nat → Name) (ms : List Mic) (d : Data Obj S) :
    execs O nm ms d = execs {O with op := op2, enter := enter2} nm ms d ∨ (execs O nm ms d).All Data.s Bad := by
  have one : ∀ (m : Mic) (d : Data Obj S), exec O nm m d = exec {O with op := op2, enter := enter2} nm m d ∨
      (exec O nm m d).All Data.s Bad := by
    intro m d
    cases m with
    | pur m => exact or_map (Act.withL d.L) (h.pexec m _) (withL_all _)
    | loc a x => exact h.lexec nm a x d
  induction ms generalizing d with
  | nil => exact .inl rfl
  | cons m ms ih =>
    cases ms with
    | nil => exact one m d
    | cons m' ms =>
      unfold PyBC.execs
      rcases one m d with e | b
      · rw [e]
        generalize exec {O with op := op2, enter := enter2} nm m d = r
        rcases r with d' | _ | _ | _ | _
        · exact ih d'
        all_goals exact .inl rfl
      · right
        generalize exec O nm m d = r at b ⊢
        rcases r with d' | _ | _ | _ | _
        · show (PyBC.execs O nm (m' :: ms) d').All Data.s Bad
          exact ((h.stays _ b).execs nm (m' :: ms) d' rfl).imp fun s e => by rw [e]; exact b
        · trivial
        · exact b
        · exact b
        · trivial

/-- One step from equal configurations gives equal ones, or a bad one; a bad one stays. -/
theorem Near.step (h : Near O op2 enter2 Bad) (c : Code) {r r2 : Cfg Nat Obj S} (hr : r = r2 ∨ r.All Bad) :
    c.step O r = c.step {O with op := op2, enter := enter2} r2 ∨ (c.step O r).All Bad := by
  rcases hr with rfl | b
  · cases r with
    | run pc d =>
      unfold Code.step
      dsimp only
      rcases c.decode pc with _ | i
      · exact .inl rfl
      · exact or_map (fun a => Act.cfg i.nxt id i.tgt (findHandler c.table i.pos) a) (h.execs _ _ d)
          (fun x => cfg_all x _ _ _)
    | done | stuck => exact .inl rfl
  · right
    cases r with
    | run pc d =>
      exact ((h.stays _ b).step c (.run pc d) rfl).imp fun s e => by rw [e]; exact b
    | done | stuck => exact b
end
end

end BCRun
