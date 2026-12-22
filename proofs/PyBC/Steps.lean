/-
What single micro operations of compiled code do, stated for the simulation proofs.
-/
import PyBC.Sim
import PyBC.PreS
set_option autoImplicit false
namespace PyBC

variable {X S A : Type}

/-- The handler does not keep more than `d` stack items. -/
def HOk (h : Option Hd) (d : Nat) : Prop :=
  match h with
  | none => True
  | some x => x.depth ≤ d

theorem HOk.mono {h : Option Hd} {d d' : Nat} (hh : HOk h d) (hd : d ≤ d') : HOk h d' := by
  cases h with
  | none => trivial
  | some x => exact Nat.le_trans hh hd

theorem HOk.succ {h : Option Hd} {d : Nat} (hh : HOk h d) : HOk h (d + 1) := hh.mono (Nat.le_succ d)

/-- Configuration after an exception `e` in code with handler `h`. -/
def thr (C : Cd) (h : Option Hd) (stk : List (Item X)) (cur : Option (Val X)) (e : Val X)
    (L : Env X) (s : S) : Cfg Cd X S := unwind (lab C) h e ⟨stk, L, cur, s⟩

theorem thr_cons {C : Cd} {h : Option Hd} {stk : List (Item X)} {x : Item X}
    {cur : Option (Val X)} {e : Val X} {L : Env X} {s : S} (hh : HOk h stk.length) :
    thr C h (x :: stk) cur e L s = thr C h stk cur e L s := by
  cases h with
  | none => rfl
  | some h =>
    have hh : h.depth ≤ stk.length := hh
    have h1 : h.depth ≤ stk.length + 1 := Nat.le_succ_of_le hh
    simp only [thr, unwind, hh, h1, ite_true, List.length_cons]
    rw [Nat.succ_sub hh, List.drop_succ_cons]

theorem thr_app {C : Cd} {h : Option Hd} {stk : List (Item X)}
    {cur : Option (Val X)} {e : Val X} {L : Env X} {s : S} (hh : HOk h stk.length) :
    ∀ xs : List (Item X), thr C h (xs ++ stk) cur e L s = thr C h stk cur e L s
  | [] => rfl
  | x :: xs => by
    rw [List.cons_append, thr_cons, thr_app hh xs]
    exact hh.mono (by simp)

/-- The handler that a construct installs for its own depth. -/
theorem thr_some {C : Cd} {l d : Nat} {b : Bool} {stk : List (Item X)}
    {cur : Option (Val X)} {e : Val X} {L : Env X} {s : S} (hd : stk.length = d) :
    thr C (some ⟨l, d, b⟩) stk cur e L s =
      .run (lab C l) ⟨.val e :: ((if b then [.lasti] else []) ++ stk), L, cur, s⟩ := by
  subst hd
  simp [thr, unwind]

theorem lab_suffix {k C : Cd} (h : k <:+ C) : lab C k.length = k := by
  obtain ⟨p, rfl⟩ := h
  simp [lab]

variable {O : Ops X S} {C : Cd} {n : Nat}

abbrev ST (O : Ops X S) (C : Cd) := cstep O C

theorem abs (O : Ops X S) (C : Cd) : Absorb (cstep O C) := cstep_absorb O C

variable {h : Option Hd} {k : Cd} {stk stk' : List (Item X)} {L : Env X} {cur : Option (Val X)}
  {s : S}

theorem s_const (c : Const) : cstep O C (.run (pi h (.const c) :: k) ⟨stk, L, cur, s⟩) =
    .run k ⟨.val (constVal c) :: stk, L, cur, s⟩ := rfl
theorem s_null : cstep O C (.run (pi h .null :: k) ⟨stk, L, cur, s⟩) =
    .run k ⟨.null :: stk, L, cur, s⟩ := rfl
theorem s_pop {v : Val X} : cstep O C (.run (pi h .pop :: k) ⟨.val v :: stk, L, cur, s⟩) =
    .run k ⟨stk, L, cur, s⟩ := rfl
theorem s_popL : cstep O C (.run (pi h .pop :: k) ⟨.lasti :: stk, L, cur, s⟩) =
    .run k ⟨stk, L, cur, s⟩ := rfl
theorem s_copy {v : Val X} : cstep O C (.run (pi h (.copy 0) :: k) ⟨.val v :: stk, L, cur, s⟩) =
    .run k ⟨.val v :: .val v :: stk, L, cur, s⟩ := rfl
theorem s_copy1 {x : Item X} {v : Val X} :
    cstep O C (.run (pi h (.copy 1) :: k) ⟨x :: .val v :: stk, L, cur, s⟩) =
    .run k ⟨.val v :: x :: .val v :: stk, L, cur, s⟩ := rfl
theorem s_swap {x y : Item X} :
    cstep O C (.run (pi h (.swap 0) :: k) ⟨x :: y :: stk, L, cur, s⟩) =
    .run k ⟨y :: x :: stk, L, cur, s⟩ := rfl
theorem s_jmp (l : Nat) : cstep O C (.run (jmp l :: k) ⟨stk, L, cur, s⟩) =
    .run (lab C l) ⟨stk, L, cur, s⟩ := rfl
theorem s_not {b : Bool} :
    cstep O C (.run (pi h .not :: k) ⟨.val (.lit (.bool b)) :: stk, L, cur, s⟩) =
    .run k ⟨.val (.lit (.bool !b)) :: stk, L, cur, s⟩ := rfl
theorem s_pjump {b c : Bool} {l : Nat} :
    cstep O C (.run (ji h (.pjump c) l :: k) ⟨.val (.lit (.bool b)) :: stk, L, cur, s⟩) =
    .run (if b = c then lab C l else k) ⟨stk, L, cur, s⟩ := by
  cases b <;> cases c <;> rfl
theorem s_isOp {a b : Val X} {inv : Bool} :
    cstep O C (.run (pi h (.isOp inv) :: k) ⟨.val b :: .val a :: stk, L, cur, s⟩) =
    .run k ⟨.val (.lit (.bool (if inv then !O.is_ a b else O.is_ a b))) :: stk, L, cur, s⟩ := rfl
theorem s_tuple {m : Nat} {vs : List (Val X)} (ht : takeVals m stk' = some (vs, stk)) :
    cstep O C (.run (pi h (.tuple m) :: k) ⟨stk', L, cur, s⟩) =
    .run k ⟨.val (.tup vs) :: stk, L, cur, s⟩ := by
  simp [cstep, pi, exec, pexec, ht, Act.withL, Act.cfg]
theorem s_setV {v : Val X} {x : Name} :
    cstep O C (.run (li h .setV x :: k) ⟨.val v :: stk, L, cur, s⟩) =
    .run k ⟨stk, L.set x (some v), cur, s⟩ := rfl
theorem s_del {x : Name} {v : Val X} (hx : L x = some v) :
    cstep O C (.run (li h .del x :: k) ⟨stk, L, cur, s⟩) =
    .run k ⟨stk, L.set x none, cur, s⟩ := by
  simp [cstep, li, exec, lexec, hx, Act.cfg]
theorem s_pushExc {e : Val X} :
    cstep O C (.run (pi h .pushExc :: k) ⟨.val e :: stk, L, cur, s⟩) =
    .run k ⟨.val e :: .saved cur :: stk, L, some e, s⟩ := rfl
theorem s_popExc {p : Option (Val X)} :
    cstep O C (.run (pi h .popExc :: k) ⟨.saved p :: stk, L, cur, s⟩) =
    .run k ⟨stk, L, p, s⟩ := rfl
theorem s_reraise0 {e : Val X} :
    cstep O C (.run (pi h (.reraise 0) :: k) ⟨.val e :: stk, L, cur, s⟩) =
    thr C h stk cur e L s := rfl
theorem s_reraise1 {e : Val X} :
    cstep O C (.run (pi h (.reraise 1) :: k) ⟨.val e :: .lasti :: stk, L, cur, s⟩) =
    thr C h (.lasti :: stk) cur e L s := rfl

/-- A form without a meaning runs for ever. -/
theorem spin_busy (hk : spin k <:+ C) (d : Data X S) : ∀ m, Busy (cstep O C) m (.run (spin k) d)
  | 0 => rfl
  | m + 1 => by
    have h1 : cstep O C (.run (spin k) d) = .run (lab C (spin k).length) d := rfl
    refine Busy.succ h1 ?_
    rw [lab_suffix hk]
    exact spin_busy hk d m

/-- Pushing `vs` from left to right. -/
def pushAll : List (Val X) → List (Item X) → List (Item X)
  | [], st => st
  | v :: vs, st => pushAll vs (.val v :: st)

theorem pushAll_eq : ∀ (vs : List (Val X)) (st : List (Item X)),
    pushAll vs st = (vs.reverse.map Item.val) ++ st
  | [], _ => rfl
  | v :: vs, st => by simp [pushAll, pushAll_eq vs]

theorem pushAll_length (vs : List (Val X)) (st : List (Item X)) :
    (pushAll vs st).length = st.length + vs.length := by
  simp [pushAll_eq, Nat.add_comm]

theorem pushAll_append (vs ws : List (Val X)) (st : List (Item X)) :
    pushAll (vs ++ ws) st = pushAll ws (pushAll vs st) := by
  simp [pushAll_eq]

theorem takeVals_rev : ∀ (vs : List (Val X)) (st : List (Item X)),
    takeVals vs.length (vs.map Item.val ++ st) = some (vs.reverse, st)
  | [], _ => rfl
  | v :: vs, st => by simp [takeVals, takeVals_rev vs]

theorem takeVals_pushAll (vs : List (Val X)) (st : List (Item X)) :
    takeVals vs.length (pushAll vs st) = some (vs, st) := by
  have h := takeVals_rev vs.reverse st
  simpa [pushAll_eq] using h

/-! ### Primitives -/

theorem call_ok {o : Op} {m : Nat} {args : List (Val X)}
    (ht : takeVals m stk' = some (args, stk)) :
    Sim (cstep O C) n (O.call o args cur s) (.run (pi h (.op o m) :: k) ⟨stk', L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  unfold Ops.call prim
  cases hr : O.opc o args cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, pexec, ht, push, hr, Act.withL, Act.cfg, thr]⟩

/-- Any instruction whose last act is to push the result of `O.opc o args`. -/
theorem push_ok {o : Op} {m : PMic} {args : List (Val X)} {k : Cd}
    (hm : pexec O m ⟨stk', cur, s⟩ = push stk cur (O.opc o args cur s)) :
    Sim (cstep O C) n (O.call o args cur s) (.run (pi h m :: k) ⟨stk', L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  unfold Ops.call prim
  cases hr : O.opc o args cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, hm, push, hr, Act.withL, Act.cfg, thr]⟩

/-- Any instruction whose last act is to drop the result of `O.opc o args`. -/
theorem drop_ok {o : Op} {m : PMic} {args : List (Val X)} {k : Cd}
    (hm : pexec O m ⟨stk', cur, s⟩ = drop stk cur (O.opc o args cur s)) :
    Sim (cstep O C) n (O.call o args cur s) (.run (pi h m :: k) ⟨stk', L, cur, s⟩)
      (fun _ s => .run k ⟨stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  unfold Ops.call prim
  cases hr : O.opc o args cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, hm, drop, hr, Act.withL, Act.cfg, thr]⟩

theorem truth_ok {v : Val X} :
    Sim (cstep O C) n (O.truth v cur s) (.run (pi h .toBool :: k) ⟨.val v :: stk, L, cur, s⟩)
      (fun b s => .run k ⟨.val (.lit (.bool b)) :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold Ops.truth prim
  cases hr : O.truthOf v cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]⟩

theorem contains_ok {a b : Val X} {inv : Bool} :
    Sim (cstep O C) n (prim (O.test .contains [a, b] cur) s)
      (.run (pi h (.contains inv) :: k) ⟨.val b :: .val a :: stk, L, cur, s⟩)
      (fun t s => .run k ⟨.val (.lit (.bool (if inv then !t else t))) :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold prim
  cases hr : O.test .contains [a, b] cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]⟩

theorem excMatch_ok {t e : Val X} (hh : HOk h stk.length) :
    Sim (cstep O C) n (prim (O.test .excMatch [e, t] cur) s)
      (.run (pi h .excMatch :: k) ⟨.val t :: .val e :: stk, L, cur, s⟩)
      (fun b s => .run k ⟨.val (.lit (.bool b)) :: .val e :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold prim
  cases hr : O.test .excMatch [e, t] cur s with
  | mk r s' =>
    cases r with
    | ok b => exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg]⟩
    | error x =>
      refine ⟨1, ?_⟩
      show _ = thr C h stk cur x L s'
      rw [← thr_cons (x := .val e) hh]
      simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]

/-- The item for `self` below the arguments. -/
def selfItem : Option (Val X) → Item X
  | some w => .val w
  | none => .null

theorem selfArgs_item (w : Option (Val X)) : selfArgs (selfItem w) = some w.toList := by
  cases w <;> rfl

theorem method_ok {a : Name} {v : Val X} :
    Sim (cstep O C) n (prim (O.method a v cur) s)
      (.run (pi h (.method a) :: k) ⟨.val v :: stk, L, cur, s⟩)
      (fun r s => .run k ⟨selfItem r.2 :: .val r.1 :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold prim
  cases hr : O.method a v cur s with
  | mk r s' =>
    cases r with
    | ok r =>
      obtain ⟨f, w⟩ := r
      cases w <;>
        exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, selfItem]⟩
    | error x => exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]⟩

theorem enter_ok {v : Val X} :
    Sim (cstep O C) n (prim (O.enter v cur) s)
      (.run (pi h .enter :: k) ⟨.val v :: stk, L, cur, s⟩)
      (fun r s => .run k ⟨.val r.2 :: .val r.1 :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold prim
  cases hr : O.enter v cur s with
  | mk r s' =>
    cases r <;>
      exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]⟩

/-- Number of values that an unpacking pushes. -/
def width (before : Nat) : Option Nat → Nat
  | none => before
  | some a => before + a + 1

theorem unpack_ok {before : Nat} {after : Option Nat} {v : Val X} :
    Sim (cstep O C) n (prim (O.unpackOf before after v cur) s)
      (.run (pi h (.unpack before after) :: k) ⟨.val v :: stk, L, cur, s⟩)
      (fun f s => .run k
        ⟨(List.range' 0 (width before after)).map (fun i => .val (f i)) ++ stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  unfold prim
  cases hr : O.unpackOf before after v cur s with
  | mk r s' =>
    cases r with
    | ok f =>
      cases after <;>
        exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, width]⟩
    | error x => exact ⟨1, by simp [steps, cstep, pi, exec, pexec, hr, Act.withL, Act.cfg, thr]⟩

theorem fail_ok {B : Type} {o : Op} {args : List (Val X)} {i : Ins} {k' : Cd}
    {d : Data X S} {ok : B → S → Cfg Cd X S}
    (hm : cstep O C (.run (i :: k') d) =
      (fail (fun s => ⟨stk, L, cur, s⟩) (O.opc o args cur s) : Act (Data X S) X S).cfg k'
        (lab C) i.tgt h) :
    Sim (cstep O C) n ((O.raise o args cur : EM X S B) s) (.run (i :: k') d) ok
      (fun e s => thr C h stk cur e L s) := by
  unfold Ops.raise
  cases hr : O.opc o args cur s with
  | mk r s' =>
    cases r <;> exact ⟨1, by simp only [steps, hm, hr, fail, Act.cfg, thr]⟩

/-! ### Variables -/

theorem loadName_ok {sc : Scope} {x : Name} {d : Nat} :
    Sim (cstep O C) n (O.loadName sc x L cur s) (.run (loadName sc x h d k) ⟨stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  unfold Ops.loadName loadName
  cases sc.kind x with
  | fast =>
    cases hx : L x with
    | some v => exact ⟨1, by simp [steps, cstep, li, exec, lexec, hx, Act.cfg]⟩
    | none => exact fail_ok (by simp [cstep, li, exec, lexec, hx])
  | cell =>
    cases hx : L x with
    | some c =>
      cases hg : O.cellGet c s with
      | some v =>
        simp only [hg]
        exact ⟨1, by simp [steps, cstep, li, exec, lexec, hx, hg, Act.cfg]⟩
      | none =>
        simp only [hg]
        exact fail_ok (by simp [cstep, li, exec, lexec, hx, hg])
    | none => exact fail_ok (by simp [cstep, li, exec, lexec, hx])
  | global => exact call_ok rfl

theorem bindName_ok {sc : Scope} {x : Name} {d : Nat} {v : Val X}
    (hk : setName sc x h d k <:+ C) :
    SimM (cstep O C) n (O.bindName sc x (some v) cur L s)
      (.run (setName sc x h d k) ⟨.val v :: stk, L, cur, s⟩)
      (fun _ L s c' => c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur) := by
  unfold Ops.bindName setName at *
  cases hs : sc.kind x with
  | fast => exact ⟨_, ⟨1, rfl⟩, rfl⟩
  | cell =>
    cases hx : L x with
    | some c =>
      exact ⟨_, ⟨1, rfl⟩, by simp [steps, cstep, li, exec, lexec, hx, Act.cfg]⟩
    | none =>
      simp only [lift, Ops.raise]
      cases hr : O.opc (.unbound x) [] cur s with
      | mk r s' =>
        cases r <;> exact ⟨1, by
          simp [steps, cstep, li, exec, lexec, hx, hr, fail, Act.cfg, thr]⟩
  | global => rw [hs] at hk; exact spin_busy hk _ n

end PyBC
