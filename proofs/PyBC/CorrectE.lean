/-
Running a compiled expression agrees with evaluating it.
-/
import PyBC.Steps
set_option autoImplicit false
namespace PyBC

variable {X S : Type}

section
variable (O : Ops X S) (C : Cd) (n : Nat)

/-- `cd` pushes the value that `ev` gives. -/
def ValOk (ev : Env X → Option (Val X) → EM X S (Val X)) (cd : CoV) : Prop :=
  ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S}, cd h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (ev L cur s) (.run (cd h d k) ⟨stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s)

/-- `cd` jumps to `l` if the truth value is `c`. -/
def CondOk (ev : Env X → Option (Val X) → EM X S Bool) (cd : Bool → Nat → CoV) : Prop :=
  ∀ {c : Bool} {l : Nat} {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X}
    {cur : Option (Val X)} {s : S}, cd c l h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (ev L cur s) (.run (cd c l h d k) ⟨stk, L, cur, s⟩)
      (fun b s => .run (if b = c then lab C l else k) ⟨stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s)

def CalleeOk (ev : Env X → Option (Val X) → EM X S (Val X × Option (Val X))) (cd : CoV) : Prop :=
  ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S}, cd h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (ev L cur s) (.run (cd h d k) ⟨stk, L, cur, s⟩)
      (fun r s => .run k ⟨selfItem r.2 :: .val r.1 :: stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s)

structure EOk (ev : EvE X S) (cd : CoE) : Prop where
  val : ValOk O C n ev.val cd.val
  cond : CondOk O C n ev.cond cd.cond
  callee : CalleeOk O C n ev.callee cd.callee

/-- Values of a list of expressions. -/
def ListOk (ev : Env X → Option (Val X) → EM X S (List (Val X))) (cd : CoV) (m : Nat) : Prop :=
  ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S}, cd h d k <:+ C → stk.length = d → HOk h d →
    Sim (cstep O C) n (ev L cur s) (.run (cd h d k) ⟨stk, L, cur, s⟩)
      (fun vs s => .run k ⟨pushAll vs stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) ∧
    ∀ vs s', ev L cur s = some (.ok vs, s') → vs.length = m

def StoreOk (ev : Val X → Option (Val X) → SM X S Unit) (cd : CoV) : Prop :=
  ∀ {h : Option Hd} {d : Nat} {k : Cd} {stk : List (Item X)} {L : Env X} {cur : Option (Val X)}
    {s : S} {v : Val X}, cd h d k <:+ C → stk.length = d → HOk h d →
    SimM (cstep O C) n (ev v cur L s) (.run (cd h d k) ⟨.val v :: stk, L, cur, s⟩)
      (fun _ L s c' => c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur)

end

variable {O : Ops X S} {C : Cd} {n : Nat}

theorem PV.sfx {f : CoV} (hf : PV f) {h : Option Hd} {d : Nat} {k : Cd} : k <:+ f h d k :=
  Pre.suffix hf (h, d) k

theorem PL.sfx {f : Nat → CoV} (hf : PL f) {l : Nat} {h : Option Hd} {d : Nat} {k : Cd} :
    k <:+ f l h d k := Pre.suffix hf (l, h, d) k

theorem sfx1 {i : Ins} {k : Cd} (h : i :: k <:+ C) : k <:+ C := (List.suffix_cons i k).trans h

theorem Sim.stop {A : Type} {k : Cd} {d : Data X S} {ok : A → S → Cfg Cd X S}
    {er : Val X → S → Cfg Cd X S} {s : S} (hk : spin k <:+ C) :
    Sim (cstep O C) n ((EM.stop : EM X S A) s) (.run (spin k) d) ok er := spin_busy hk d n

theorem SimM.stop {A : Type} {k : Cd} {d : Data X S} {ok : A → Env X → S → Cfg Cd X S → Prop}
    {er : Val X → Env X → S → Cfg Cd X S} {L : Env X} {s : S} (hk : spin k <:+ C) :
    SimM (cstep O C) n ((SM.stop : SM X S A) L s) (.run (spin k) d) ok er := spin_busy hk d n

theorem EOk.of {ev : Env X → Option (Val X) → EM X S (Val X)} {cd : CoV}
    (hv : ValOk O C n ev cd) : EOk O C n (.of O ev) (.of cd) where
  val := hv
  cond := by
    intro c l h d k stk L cur s hs hl hh
    refine Sim.bind (abs O C) (hv hs hl hh) (fun _ _ => rfl) fun v s' _ => ?_
    exact truth_ok.after (fun b s' _ => ⟨1, s_pjump⟩) fun _ _ => rfl
  callee := by
    intro h d k stk L cur s hs hl hh
    refine Sim.bind (abs O C) (hv hs hl hh) (fun _ _ => rfl) fun v s' _ => ?_
    exact .pure ⟨1, rfl⟩

/-! ### Constants -/

theorem foldInt_ok {b : BinOp} {x y z : Nat} (h : foldInt b x y = some z)
    (cur : Option (Val X)) (s : S) :
    O.call (.binary b false) [.lit (.int x), .lit (.int y)] cur s =
      some (.ok (.lit (.int z)), s) := by
  simp [Ops.call, prim, Ops.opc, Ops.intLits, h]

mutual
theorem constOf_ok : ∀ (e : Expr) (c : Const), constOf e = some c → ∀ sc (L : Env X) cur (s : S),
    (evalE O n sc e).val L cur s = some (.ok (constVal c), s)
  | .const c, _, h, sc, L, cur, s => by cases h; rfl
  | .absent, _, h, sc, L, cur, s => by cases h; rfl
  | .binop o l r, c, h, sc, L, cur, s => by
    have hl := constOf_ok l
    have hr := constOf_ok r
    unfold constOf at h
    split at h
    · rename_i a b ha hb
      cases hf : foldInt o a b with
      | none => simp [hf] at h
      | some z =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        subst h
        have h1 := hl _ ha sc L cur s
        have h2 := hr _ hb sc L cur s
        have h3 := foldInt_ok (O := O) hf cur s
        rw [evalE]
        simp only [EvE.of, bind, h1, h2, constVal]
        exact h3
    · cases h
  | .tuple es, c, h, sc, L, cur, s => by
    have hes := constsOf_ok es
    unfold constOf at h
    cases he : constsOf es with
    | none => simp [he] at h
    | some cs =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := hes _ he
      rw [evalE]
      simp only [EvE.of, h2, Bool.false_eq_true, ↓reduceIte, bind, h1 sc L cur s, pure, constVal]
  | .joined (.cons (.const c) .nil), _, h, sc, L, cur, s => by
    cases h; rw [evalE]; rfl
  | .joined .nil, _, h, _, _, _, _ => by cases h
  | .joined (.cons e (.cons _ _)), _, h, _, _, _, _ => by cases e <;> cases h
  | .joined (.cons (.name _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.attr _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.subscript _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.slice _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.binop _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.not _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.boolop _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.compare _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.call _ _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.ifExp _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.tuple _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.list _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.set _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.dict _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.starred _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.joined _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.formatted _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.comp _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.genexp _ _ _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons (.yield _) .nil), _, h, _, _, _, _ => by cases h
  | .joined (.cons .absent .nil), _, h, _, _, _, _ => by cases h
  | .name _, _, h, _, _, _, _ => by cases h
  | .attr _ _, _, h, _, _, _, _ => by cases h
  | .subscript _ _, _, h, _, _, _, _ => by cases h
  | .slice _ _, _, h, _, _, _, _ => by cases h
  | .not _, _, h, _, _, _, _ => by cases h
  | .boolop _ _, _, h, _, _, _, _ => by cases h
  | .compare _ _ _, _, h, _, _, _, _ => by cases h
  | .call _ _ _ _, _, h, _, _, _, _ => by cases h
  | .ifExp _ _ _, _, h, _, _, _, _ => by cases h
  | .list _, _, h, _, _, _, _ => by cases h
  | .set _, _, h, _, _, _, _ => by cases h
  | .dict _, _, h, _, _, _, _ => by cases h
  | .starred _, _, h, _, _, _, _ => by cases h
  | .formatted _ _, _, h, _, _, _, _ => by cases h
  | .comp _ _ _, _, h, _, _, _, _ => by cases h
  | .genexp _ _ _, _, h, _, _, _, _ => by cases h
  | .yield _, _, h, _, _, _, _ => by cases h

theorem constsOf_ok : ∀ (es : Exprs) (cs : Consts), constsOf es = some cs →
    (∀ sc (L : Env X) cur (s : S), evalEs O n sc es L cur s = some (.ok (constVals cs), s)) ∧
    es.hasStar = false
  | .nil, _, h => by cases h; exact ⟨fun _ _ _ _ => rfl, rfl⟩
  | .cons e es, cs, h => by
    have he := constOf_ok e
    have hes := constsOf_ok es
    unfold constsOf at h
    split at h
    · rename_i c cs' h1 h2
      cases h
      obtain ⟨h3, h4⟩ := hes _ h2
      refine ⟨fun sc L cur s => ?_, ?_⟩
      · have h5 := he _ h1 sc L cur s
        have h6 := h3 sc L cur s
        rw [evalEs]
        simp only [bind, h5, h6, pure, constVals]
      · cases e <;> first | exact h4 | cases h1
    · cases h
end

end PyBC
