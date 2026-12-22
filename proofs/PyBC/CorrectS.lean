/-
Running a compiled block agrees with evaluating it.
-/
import PyBC.CorrectM
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PyBC

variable {A B X S P : Type}

theorem SimM.err {f : Cfg P X S → Cfg P X S} {n : Nat}
    {r : Option (Except (Val X) A × Env X × S)} {c : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er er' : Val X → Env X → S → Cfg P X S}
    (h : SimM f n r c ok er) (he : ∀ e L s, Star f (er e L s) (er' e L s)) :
    SimM f n r c ok er' := by
  match r, h with
  | none, h => exact h
  | some (.ok _, _, _), h => exact h
  | some (.error e, L, s), h => exact Star.trans h (he e L s)

theorem Sim.err {f : Cfg P X S → Cfg P X S} {n : Nat}
    {r : Option (Except (Val X) A × S)} {c : Cfg P X S}
    {ok : A → S → Cfg P X S} {er er' : Val X → S → Cfg P X S}
    (h : Sim f n r c ok er) (he : ∀ e s, Star f (er e s) (er' e s)) : Sim f n r c ok er' := by
  match r, h with
  | none, h => exact h
  | some (.ok _, _), h => exact h
  | some (.error e, s), h => exact Star.trans h (he e s)

theorem SimM.lift_tail {f : Cfg P X S → Cfg P X S} {n : Nat} {m : Env X → EM X S A} {L : Env X}
    {s : S} {c : Cfg P X S} {ok : A → S → Cfg P X S} {ok' : A → Env X → S → Cfg P X S → Prop}
    {er : Val X → S → Cfg P X S} {er' : Val X → Env X → S → Cfg P X S} (hf : Absorb f)
    (hm : Sim f n (m L s) c ok er) (her : ∀ e s, er e s = er' e L s)
    (ho : ∀ a s', ok' a L s' (ok a s')) :
    SimM f n (lift m L s) c ok' er' := by
  have := SimM.lift_bind (g := fun a => (Pure.pure a : SM X S A)) hf hm her
    (ok' := ok') fun a s' _ => SimM.pure (.refl _ _) (ho a s')
  rwa [SM.bind_pure] at this

section
variable (O : Ops X S) (C : Cd) (n : Nat)

/-- Where a `return v` ends up: at the code that leaves the blocks `bs`. -/
def RetAt (bs : List Block) (stk : List (Item X)) (cur : Option (Val X)) (v : Val X) (L : Env X)
    (s : S) (c' : Cfg Cd X S) : Prop :=
  ∃ (o : Option Const) (kr : Cd), leave o kr bs <:+ C ∧
    match o with
    | none => c' = .run (leave none kr bs) ⟨.val v :: stk, L, cur, s⟩
    | some c => v = constVal c ∧ c' = .run (leave (some c) kr bs) ⟨stk, L, cur, s⟩

def Ends (bs : List Block) (k : Cd) (stk : List (Item X)) (cur : Option (Val X)) (fl : Flow X)
    (L : Env X) (s : S) (c' : Cfg Cd X S) : Prop :=
  match fl with
  | .go => c' = .run k ⟨stk, L, cur, s⟩
  | .ret v => RetAt C bs stk cur v L s c'

def StmtOk (ev : Option (Val X) → SM X S (Flow X)) (cd : CoS) : Prop :=
  ∀ {h : Option Hd} {d : Nat} {bs : List Block} {k : Cd} {stk : List (Item X)} {L : Env X}
    {cur : Option (Val X)} {s : S}, cd h d bs k <:+ C → stk.length = d → HOk h d →
    SimM (cstep O C) n (ev cur L s) (.run (cd h d bs k) ⟨stk, L, cur, s⟩)
      (Ends C bs k stk cur) (thr C h stk cur)

end

variable {O : Ops X S} {C : Cd} {n : Nat} {h : Option Hd} {k : Cd} {stk : List (Item X)}
  {cur : Option (Val X)} {L : Env X} {s : S}

theorem PS.sfx {f : CoS} (hf : PS f) {h : Option Hd} {d : Nat} {bs : List Block} {k : Cd} :
    k <:+ f h d bs k := Pre.suffix (hf (shape bs)) (h, d, ⟨bs, rfl⟩) k

/-! ### Leaving blocks -/

theorem loop_ret {bs : List Block} {it v : Val X} {c' : Cfg Cd X S}
    (hr : RetAt C (.loop h :: bs) (.val it :: stk) cur v L s c') :
    ∃ c2, Star (cstep O C) c' c2 ∧ RetAt C bs stk cur v L s c2 := by
  obtain ⟨o, kr, hs, ho⟩ := hr
  cases o with
  | none =>
    subst ho
    exact ⟨_, ⟨2, rfl⟩, none, kr, sfx1 (sfx1 hs), rfl⟩
  | some c =>
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨_, ⟨1, rfl⟩, some c, kr, sfx1 hs, rfl, rfl⟩

theorem exitCall_ok {x : Val X} {K : Cd} :
    Sim (cstep O C) n (O.call .call [x, .lit .none, .lit .none, .lit .none] cur s)
      (.run (pi h (.const .none) :: pi h (.const .none) :: pi h (.const .none) ::
        pi h (.call 2) :: pi h .pop :: K) ⟨.val x :: stk, L, cur, s⟩)
      (fun _ s => .run K ⟨stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  refine Sim.step (abs O C) (s_const _) (Sim.step (abs O C) (s_const _)
    (Sim.step (abs O C) (s_const _) ?_))
  exact (push_ok (stk := stk) rfl).after (fun v s _ => ⟨1, rfl⟩) fun _ _ => rfl

theorem with_ret {bs : List Block} {x v : Val X} {c' : Cfg Cd X S} (hh : HOk h stk.length)
    (hr : RetAt C (.with_ h :: bs) (.val x :: stk) cur v L s c') :
    SimM (cstep O C) n ((do
        let _ ← lift fun _ => O.call .call [x, .lit .none, .lit .none, .lit .none] cur
        pure (.ret v) : SM X S (Flow X)) L s) c'
      (fun fl L s c2 => fl = .ret v ∧ RetAt C bs stk cur v L s c2) (thr C h stk cur) := by
  obtain ⟨o, kr, hs, ho⟩ := hr
  cases o with
  | none =>
    subst ho
    refine SimM.step (abs O C) s_swap ?_
    refine SimM.lift_bind (abs O C) exitCall_ok (fun _ _ => thr_cons hh) fun _ s' _ => ?_
    exact .pure (.refl _ _) ⟨rfl, none, kr, sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 hs))))), rfl⟩
  | some c =>
    obtain ⟨rfl, rfl⟩ := ho
    refine SimM.lift_bind (abs O C) exitCall_ok (fun _ _ => rfl) fun _ s' _ => ?_
    exact .pure (.refl _ _) ⟨rfl, some c, kr, sfx1 (sfx1 (sfx1 (sfx1 (sfx1 hs)))), rfl, rfl⟩

theorem noRet_ok {m : SM X S (Flow X)} {bs : List Block} {c : Cfg Cd X S}
    {er : Val X → Env X → S → Cfg Cd X S}
    (hm : SimM (cstep O C) n (m L s) c (Ends C (.stop :: bs) k stk cur) er) :
    SimM (cstep O C) n (noRet m L s) c (fun fl L s c' => fl = .go ∧ c' = .run k ⟨stk, L, cur, s⟩)
      er := by
  refine SimM.bind (abs O C) hm (fun _ _ _ => rfl) ?_
  intro fl L' s' c' _ hc
  cases fl with
  | go => exact .pure (.refl _ _) ⟨rfl, hc⟩
  | ret v =>
    obtain ⟨o, kr, hs, ho⟩ := hc
    cases o with
    | none => subst ho; exact SimM.stop hs
    | some c => obtain ⟨_, rfl⟩ := ho; exact SimM.stop hs

/-- The last part of a handler: from any stack above the saved exception to the outer handler. -/
theorem cleanup_ok {m : Nat} {cur' : Option (Val X)} {e : Val X} (hs : cleanup h k <:+ C)
    (hh : HOk h stk.length) (ys zs : List (Item X)) (hm : (ys ++ stk).length + 1 = m) :
    Star (cstep O C) (thr C (some ⟨(cleanup h k).length, m, true⟩)
      (zs ++ .saved cur :: (ys ++ stk)) cur' e L s) (thr C h stk cur e L s) := by
  have h1 : (Item.saved cur :: (ys ++ stk)).length = m := by simpa using hm
  rw [thr_app (h := some ⟨(cleanup h k).length, m, true⟩)
    (stk := .saved cur :: (ys ++ stk)) (Nat.le_of_eq h1.symm) zs, thr_some h1, lab_suffix hs]
  refine Star.trans ⟨3, rfl⟩ ?_
  refine ⟨0, ?_⟩
  exact thr_app hh (.lasti :: .saved cur :: ys)

/-! ### `with` -/

theorem withCode_ok {inner : CoS} {evi : Val X → SM X S (Flow X)} {d : Nat} {bs : List Block}
    (pi' : PS inner)
    (hi : ∀ {h : Option Hd} {bs : List Block} {k : Cd} {x v : Val X} {L : Env X} {s : S},
      inner h (d + 1) bs k <:+ C → HOk h (d + 1) →
      SimM (cstep O C) n (evi v L s)
        (.run (inner h (d + 1) bs k) ⟨.val v :: .val x :: stk, L, cur, s⟩)
        (Ends C bs k (.val x :: stk) cur) (thr C h (.val x :: stk) cur))
    (hs : withCode inner h d bs k <:+ C) (hd : stk.length = d) (hh : HOk h d) {m : Val X} :
    SimM (cstep O C) n ((do
        let r ← lift fun _ => prim (O.enter m cur)
        O.withExit cur r.1 (evi r.2) : SM X S (Flow X)) L s)
      (.run (withCode inner h d bs k) ⟨.val m :: stk, L, cur, s⟩)
      (Ends C bs k stk cur) (thr C h stk cur) := by
  subst hd
  unfold withCode at hs ⊢
  dsimp only at hs ⊢
  generalize hcl : cleanup h k = clean at hs ⊢
  generalize hhc : (some ⟨clean.length, stk.length + 3, true⟩ : Option Hd) = hc at hs ⊢
  generalize hsup : pi hc .pop :: pi h .popExc :: pi h .pop :: pi h .pop :: jmp k.length ::
    clean = sup at hs ⊢
  generalize hha : pi hc .pushExc :: pi hc .exitExc :: pi hc .toBool ::
    ji hc (.pjump true) sup.length :: pi hc (.reraise 2) :: sup = hand at hs ⊢
  have s1 := sfx1 hs
  have s2 := pi'.sfx.trans s1
  have s3 : hand <:+ C := sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 s2)))))
  have s4 : sup <:+ C := by rw [← hha] at s3; exact sfx1 (sfx1 (sfx1 (sfx1 (sfx1 s3))))
  have s5 : clean <:+ C := by rw [← hsup] at s4; exact sfx1 (sfx1 (sfx1 (sfx1 (sfx1 s4))))
  have s6 : k <:+ C := by rw [← hcl] at s5; exact sfx1 (sfx1 (sfx1 s5))
  have hclean : ∀ (zs : List (Item X)) (x : Val X) (e : Val X) (cur' : Option (Val X)) (L : Env X)
      (s : S), Star (cstep O C)
        (thr C hc (zs ++ .saved cur :: ([.lasti, .val x] ++ stk)) cur' e L s)
        (thr C h stk cur e L s) := by
    intro zs x e cur' L s
    rw [← hhc, ← hcl]
    exact cleanup_ok (hcl ▸ s5) hh _ zs (by simp)
  refine SimM.lift_bind (abs O C) enter_ok (fun _ _ => rfl) fun r s' _ => ?_
  obtain ⟨x, v⟩ := r
  have hin := hi (x := x) (v := v) (L := L) (s := s') s1 (HOk.some (Nat.le_refl _))
  unfold Ops.withExit
  match hr : evi v L s' with
  | none => rw [hr] at hin; dsimp only; exact hin
  | some (.ok fl, L', s2') =>
    rw [hr] at hin; dsimp only
    obtain ⟨c', hc1, hc2⟩ := hin
    refine SimM.star (abs O C) hc1 ?_
    cases fl with
    | go =>
      subst hc2
      refine SimM.lift_bind (abs O C) exitCall_ok (fun _ _ => rfl) fun _ s' _ => ?_
      exact .pure ⟨1, rfl⟩ (by show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s6])
    | ret v =>
      refine (with_ret hh hc2).imp ?_ (fun _ _ _ => rfl)
      rintro _ L s c' - ⟨rfl, h2⟩
      exact h2
  | some (.error e, L', s2') =>
    rw [hr] at hin; dsimp only
    have hin : Star _ _ _ := hin
    rw [thr_some (by simp), lab_suffix s3] at hin
    refine SimM.star (abs O C) hin ?_
    rw [← hha]
    refine SimM.step (abs O C) s_pushExc ?_
    refine SimM.lift_bind (abs O C) ((push_ok (o := .exitExc) (m := .exitExc) (args := [x, e])
      (stk := .val e :: .saved cur :: .lasti :: .val x :: stk) rfl).err
        (er' := fun e s => thr C h stk cur e L' s) fun e2 s => hclean [.val e] x e2 _ L' s)
      (fun _ _ => rfl) fun r s' _ => ?_
    refine SimM.lift_bind (abs O C) (truth_ok.err
        (er' := fun e s => thr C h stk cur e L' s) fun e2 s => hclean [.val e] x e2 _ L' s)
      (fun _ _ => rfl) fun b s' _ => ?_
    refine SimM.step (abs O C) s_pjump ?_
    cases b with
    | true =>
      rw [ite_eq_left rfl, lab_suffix s4, ← hsup]
      exact .pure (c' := .run k ⟨stk, L', cur, s'⟩)
        ⟨5, by show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s6]⟩ rfl
    | false =>
      show Star _ _ _
      exact Star.head (b := thr C hc (.saved cur :: .lasti :: .val x :: stk) (some e) e L' s') rfl
        (hclean [] x e _ L' s')

/-! ### `try` -/

theorem tryExcept_ok {m els : SM X S (Flow X)} {hev : Val X → SM X S (Flow X)} {cm cels : CoS}
    {chs : Nat → Option Hd → CoV} {d : Nat} {bs : List Block}
    (pm : PS cm) (pe : PS cels)
    (ph : Pre (fun (a : Nat × Option Hd × Option Hd × Nat) k => chs a.1 a.2.1 a.2.2.1 a.2.2.2 k))
    (hs : exceptCode cm chs cels h d bs k <:+ C) (hd : stk.length = d) (hh : HOk h d)
    (hm : ∀ {h : Option Hd} {k : Cd} {s : S}, cm h d bs k <:+ C → HOk h d →
      SimM (cstep O C) n (m L s) (.run (cm h d bs k) ⟨stk, L, cur, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur))
    (he : ∀ {k : Cd} {L : Env X} {s : S}, cels h d bs k <:+ C →
      SimM (cstep O C) n (els L s) (.run (cels h d bs k) ⟨stk, L, cur, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur))
    (hhs : ∀ {hc : Option Hd} {K : Cd} {e : Val X} {L : Env X} {s : S},
      chs k.length h hc d K <:+ C → HOk hc (d + 1) →
      (∀ zs e' L s, Star (cstep O C) (thr C hc (zs ++ .saved cur :: stk) (some e) e' L s)
        (thr C h stk cur e' L s)) →
      (∀ L s, Star (cstep O C) (.run K ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
        (thr C h stk cur e L s)) →
      SimM (cstep O C) n (hev e L s)
        (.run (chs k.length h hc d K) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur)) :
    SimM (cstep O C) n (tryExcept m hev els L s)
      (.run (exceptCode cm chs cels h d bs k) ⟨stk, L, cur, s⟩)
      (Ends C bs k stk cur) (thr C h stk cur) := by
  subst hd
  unfold exceptCode at hs ⊢
  dsimp only at hs ⊢
  generalize hcl : cleanup h k = clean at hs ⊢
  generalize hhc : (some ⟨clean.length, stk.length + 1, true⟩ : Option Hd) = hc at hs ⊢
  generalize hha : pi hc .pushExc :: chs k.length h hc stk.length (pi hc (.reraise 0) :: clean) =
    hand at hs ⊢
  have s1 := pm.sfx.trans hs
  have s2 : hand <:+ C := sfx1 (pe.sfx.trans s1)
  have s3 : chs k.length h hc stk.length (pi hc (.reraise 0) :: clean) <:+ C := by
    rw [← hha] at s2; exact sfx1 s2
  have s4 : clean <:+ C := sfx1 ((Pre.suffix ph (_, _, _, _) _).trans s3)
  have s5 : k <:+ C := by rw [← hcl] at s4; exact sfx1 (sfx1 (sfx1 s4))
  have hclean : ∀ zs cur' e' L s, Star (cstep O C) (thr C hc (zs ++ .saved cur :: stk) cur' e' L s)
      (thr C h stk cur e' L s) := by
    intro zs cur' e' L s
    rw [← hhc, ← hcl]
    exact cleanup_ok (hcl ▸ s4) hh [] zs (by simp)
  have hin := hm (s := s) hs (HOk.some (Nat.le_refl _))
  unfold tryExcept
  match hr : m L s with
  | none => rw [hr] at hin; dsimp only; exact hin
  | some (.ok .go, L', s') =>
    rw [hr] at hin; dsimp only
    obtain ⟨c', hc1, hc2⟩ := hin
    subst hc2
    refine SimM.star (abs O C) hc1 ((he s1).after ?_ fun _ _ _ => rfl)
    intro fl L s c' _ hc
    cases fl with
    | go =>
      subst hc
      exact ⟨.run k ⟨stk, L, cur, s⟩, ⟨1, by
        show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s5]⟩, rfl⟩
    | ret v => exact ⟨c', .refl _ _, hc⟩
  | some (.ok (.ret v), L', s') => rw [hr] at hin; dsimp only; exact hin
  | some (.error e, L', s') =>
    rw [hr] at hin; dsimp only
    have hin : Star _ _ _ := hin
    rw [thr_some rfl, lab_suffix s2] at hin
    refine SimM.star (abs O C) hin ?_
    rw [← hha]
    refine SimM.step (abs O C) s_pushExc ?_
    refine hhs s3 (by rw [← hhc]; exact Nat.le_refl _) (fun zs e' L s => hclean zs _ e' L s) ?_
    intro L s
    exact Star.head (b := thr C hc (.saved cur :: stk) (some e) e L s) rfl (hclean [] _ e L s)

theorem tryFinally_ok {m : SM X S (Flow X)} {fev : Option (Val X) → SM X S (Flow X)}
    {cm cf : CoS} {d : Nat} {bs : List Block} (pm : PS cm) (pf : PS cf)
    (hs : finallyCode cm cf h d bs k <:+ C) (hd : stk.length = d) (hh : HOk h d)
    (hm : ∀ {h : Option Hd} {k : Cd} {s : S}, cm h d [.stop] k <:+ C → HOk h d →
      SimM (cstep O C) n (m L s) (.run (cm h d [.stop] k) ⟨stk, L, cur, s⟩)
        (Ends C [.stop] k stk cur) (thr C h stk cur))
    (hf : StmtOk O C n fev cf) :
    SimM (cstep O C) n (tryFinally cur m fev L s)
      (.run (finallyCode cm cf h d bs k) ⟨stk, L, cur, s⟩)
      (Ends C bs k stk cur) (thr C h stk cur) := by
  subst hd
  unfold finallyCode at hs ⊢
  dsimp only at hs ⊢
  generalize hcl : cleanup h k = clean at hs ⊢
  generalize hhc : (some ⟨clean.length, stk.length + 1, true⟩ : Option Hd) = hc at hs ⊢
  generalize hha : pi hc .pushExc :: cf hc (stk.length + 2) [.stop] (pi hc (.reraise 0) :: clean) =
    hand at hs ⊢
  have s1 := pm.sfx.trans hs
  have s2 : hand <:+ C := sfx1 (pf.sfx.trans s1)
  have s3 : cf hc (stk.length + 2) [.stop] (pi hc (.reraise 0) :: clean) <:+ C := by
    rw [← hha] at s2; exact sfx1 s2
  have s4 : clean <:+ C := sfx1 (pf.sfx.trans s3)
  have s5 : k <:+ C := by rw [← hcl] at s4; exact sfx1 (sfx1 (sfx1 s4))
  have hclean : ∀ zs cur' e' L s, Star (cstep O C) (thr C hc (zs ++ .saved cur :: stk) cur' e' L s)
      (thr C h stk cur e' L s) := by
    intro zs cur' e' L s
    rw [← hhc, ← hcl]
    exact cleanup_ok (hcl ▸ s4) hh [] zs (by simp)
  have hin := noRet_ok (hm (s := s) hs (HOk.some (Nat.le_refl _)))
  unfold tryFinally
  match hr : noRet m L s with
  | none => rw [hr] at hin; dsimp only; exact hin
  | some (.ok fl, L', s') =>
    rw [hr] at hin; dsimp only
    obtain ⟨c', hc1, -, rfl⟩ := hin
    refine SimM.star (abs O C) hc1 ((noRet_ok (hf s1 rfl hh)).after ?_ fun _ _ _ => rfl)
    rintro fl L s c' - ⟨rfl, rfl⟩
    exact ⟨.run k ⟨stk, L, cur, s⟩, ⟨1, by
      show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s5]⟩, rfl⟩
  | some (.error e, L', s') =>
    rw [hr] at hin; dsimp only
    have hin : Star _ _ _ := hin
    rw [thr_some rfl, lab_suffix s2] at hin
    refine SimM.star (abs O C) hin ?_
    rw [← hha]
    refine SimM.step (abs O C) s_pushExc ?_
    have hfin := (noRet_ok (hf (L := L') (cur := some e) (s := s')
      (stk := .val e :: .saved cur :: stk) s3 (by simp)
      (by rw [← hhc]; exact Nat.le_succ _))).err (er' := thr C h stk cur)
      fun e' L s => hclean [.val e] _ e' L s
    refine SimM.bind (abs O C) hfin (fun _ _ _ => rfl) ?_
    rintro fl L s c' - ⟨rfl, rfl⟩
    exact Star.head (b := thr C hc (.saved cur :: stk) (some e) e L s) rfl (hclean [] _ e L s)

/-! ### Assignments -/

theorem storeEach_ok (sc : Scope) : ∀ (ts : Exprs) {d : Nat} {k : Cd} {L : Env X} {s : S}
    {v : Val X}, cEach sc ts h d k <:+ C → stk.length = d → HOk h d →
    SimM (cstep O C) n (storeEach O n sc v cur ts L s)
      (.run (cEach sc ts h d k) ⟨.val v :: stk, L, cur, s⟩)
      (fun _ L s c' => c' = .run k ⟨stk, L, cur, s⟩) (thr C h stk cur)
  | .nil, d, k, L, s, v, hs, hd, hh => ⟨_, ⟨1, rfl⟩, rfl⟩
  | .cons t .nil, d, k, L, s, v, hs, hd, hh => by
    rw [cEach] at hs ⊢
    refine SimM.bind (abs O C) (simStore t sc hs hd hh) (fun _ _ _ => rfl) ?_
    rintro - L s c' - rfl
    exact ⟨_, .refl _ _, rfl⟩
  | .cons t (.cons t2 ts), d, k, L, s, v, hs, hd, hh => by
    have e1 : cEach sc (.cons t (.cons t2 ts)) h d k = pi h (.copy 0) :: cT sc t h (d + 1)
        (cEach sc (.cons t2 ts) h d k) := by rw [cEach]; intro h; cases h
    rw [e1] at hs ⊢
    refine SimM.step (abs O C) s_copy ?_
    refine SimM.bind (abs O C) (simStore t sc (sfx1 hs) (congrArg (· + 1) hd) hh.succ)
      (fun _ _ _ => thr_cons (hd ▸ hh)) ?_
    rintro - L s c' - rfl
    exact storeEach_ok sc (.cons t2 ts) ((cT_pre t sc).sfx.trans (sfx1 hs)) hd hh

/-- A comprehension with any normal end. -/
theorem simComp (sc : Scope) (kd : CompKind) (elt : Expr) (gens : Gens) {d : Nat}
    {out : Option Hd → Cd → Cd} {okc : Val X → S → Cfg Cd X S} {ys : List Name} {z : Name}
    (h0 : ¬gens.targets.isEmpty = true) (hyz : dedup gens.targets = ys ++ [z]) (p3 : Pre out)
    (hs : compCode kd (dedup gens.targets) (cFirst sc gens)
      (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
        (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k))) out h d k <:+ C)
    (hd : stk.length = d) (hh : HOk h d)
    (h4 : ∀ K v L' s, (∀ y, y ∉ gens.targets → L' y = L y) → (K = jmp k.length :: K.tail) →
      k <:+ C → Star (cstep O C) (.run (out h K)
        ⟨.val v :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk), L', cur, s⟩)
        (okc v s)) :
    Sim (cstep O C) n ((evalE O n sc (.comp kd elt gens)).val L cur s)
      (.run (compCode kd (dedup gens.targets) (cFirst sc gens)
        (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
          (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k))) out h d k)
        ⟨stk, L, cur, s⟩) okc (fun e s => thr C h stk cur e L s) := by
  have he := simE (O := O) (C := C) (n := n) elt (sc.within gens.targets)
  have hf : ValOk O C n (evalFirst O n sc gens) (cFirst sc gens) := simFirst gens sc
  rw [evalE]
  dsimp only [EvE.of]
  rw [ite_eq_right h0]
  have hne : gens ≠ .nil := by intro h1; subst h1; exact h0 rfl
  refine comp_ok (ev2 := fun i acc => evalGens O n (sc.within gens.targets) gens (some i) (do
      let v ← lift fun L => (evalE O n (sc.within gens.targets) elt).val L cur
      let _ ← lift fun _ => O.call kd.add [acc, v] cur
      pure .go) cur) hyz (cFirst_pre gens sc) (cGens_pre gens _ _ _ (fun _ =>
      (cE_pre elt _).val.at _ _ (.cons _ .id))) p3 hs hd ?_ ?_ ?_ h4
  · exact fun K hK => hf hK hd hh
  · intro i acc s hc sv K hK hsv hhc
    refine simGens gens (sc.within gens.targets) true gens.count
      (P := fun st => st[gens.count]? = some (.val acc))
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

theorem compAssign_ok (sc : Scope) (t : Name) (kd : CompKind) (elt : Expr) (gens : Gens) {d : Nat}
    (h0 : ¬gens.targets.isEmpty = true) (ht : t ∉ gens.targets)
    (hs : compCode kd (dedup gens.targets) (cFirst sc gens)
      (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
        (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k)))
        (compOutTo t (dedup gens.targets)) h d k <:+ C)
    (hd : stk.length = d) (hh : HOk h d) :
    Sim (cstep O C) n ((evalE O n sc (.comp kd elt gens)).val L cur s)
      (.run (compCode kd (dedup gens.targets) (cFirst sc gens)
        (cGens (sc.within gens.targets) gens true gens.count (fun i h d k =>
          (cE (sc.within gens.targets) elt).val h d (pi h (.into kd.add 1 i) :: k)))
        (compOutTo t (dedup gens.targets)) h d k)
        ⟨stk, L, cur, s⟩) (fun v s => .run k ⟨stk, L.set t (some v), cur, s⟩)
        (fun e s => thr C h stk cur e L s) := by
  obtain ⟨ys, z, hyz⟩ : ∃ ys z, dedup gens.targets = ys ++ [z] := by
    have hne : dedup gens.targets ≠ [] := by
      intro h1
      cases ht : gens.targets with
      | nil => simp [ht] at h0
      | cons x xs => rw [ht] at h1; cases h1
    exact ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  refine simComp sc kd elt gens h0 hyz (compOutTo_pre _ _) hs hd hh ?_
  intro K v L' s hL hK hk
  unfold compOutTo
  refine Star.head s_setV ?_
  have e0 : (dedup gens.targets).dropLast.reverse ++ (dedup gens.targets).getLast?.toList =
      ys.reverse ++ [z] := by simp [hyz]
  rw [e0]
  have hr := restores_ok (O := O) (C := C) (h := h) (k := K) (cur := cur) (s := s)
    (stk := stk) L (ys.reverse ++ [z]) (Env.set L' t (some v))
  have e1 : (ys.reverse ++ [z]).map (fun x => itemOf (L x)) ++ stk =
      ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk := by simp
  have e2 : (fun y => if (ys.reverse ++ [z]).contains y then L y else (Env.set L' t (some v)) y) =
      L.set t (some v) := by
    funext y
    have hm : y ∈ ys.reverse ++ [z] ↔ y ∈ gens.targets := by
      rw [← mem_dedup y gens.targets, hyz]; simp
    by_cases hy : y ∈ gens.targets
    · have : y ≠ t := fun e => ht (e ▸ hy)
      simp only [List.contains_iff_mem, hm, hy, ite_true, Env.set, this, ite_false]
    · simp only [List.contains_iff_mem, hm, hy, ite_false, Env.set]
      by_cases hyt : y = t
      · simp [hyt]
      · simp [hyt, hL y hy]
  rw [e1, e2] at hr
  refine hr.trans ⟨1, ?_⟩
  rw [hK]
  show Cfg.run (lab C k.length) _ = _
  rw [lab_suffix hk]

/-! ### Statements -/

theorem raise_ok {o : Op} {args : List (Val X)} {i : Ins} {k' : Cd} {d : Data X S}
    {bs : List Block}
    (hm : cstep O C (.run (i :: k') d) =
      (fail (fun s => ⟨stk, L, cur, s⟩) (O.opc o args cur s) : Act (Data X S) X S).cfg k'
        (lab C) i.tgt h) :
    SimM (cstep O C) n ((lift fun _ => O.raise o args cur : SM X S (Flow X)) L s)
      (.run (i :: k') d) (Ends C bs k stk cur) (thr C h stk cur) := by
  unfold lift Ops.raise
  cases hr : O.opc o args cur s with
  | mk r s' =>
    cases r <;> (simp only [hr]; exact ⟨1, by simp only [steps, hm, hr, fail, Act.cfg, thr]⟩)

theorem assign_ok (sc : Scope) (ts : Exprs) (e : Expr) :
    StmtOk O C n (evalS O n sc (.assign ts e)) (cS sc (.assign ts e)) := by
  intro h d bs k stk L cur s hs hd hh
  have gen : (cE sc e).val h d (cEach sc ts h d k) <:+ C →
      SimM (cstep O C) n (evalS O n sc (.assign ts e) cur L s)
        (.run ((cE sc e).val h d (cEach sc ts h d k)) ⟨stk, L, cur, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur) := by
    intro hs
    rw [evalS]
    refine SimM.lift_bind (abs O C) ((simE e sc).val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
    refine SimM.bind (abs O C) (storeEach_ok sc ts ((cE_pre e sc).val.sfx.trans hs) hd hh)
      (fun _ _ _ => rfl) ?_
    rintro - L s c' - rfl
    exact .pure (.refl _ _) rfl
  rw [cS] at hs ⊢
  dsimp only at hs ⊢
  split at hs
  · rename_i t1 t2 e1 e2
    by_cases hc : ((constsOf (.cons e1 (.cons e2 .nil))).isSome ||
        (Exprs.cons e1 (.cons e2 .nil)).hasStar || (Exprs.cons t1 (.cons t2 .nil)).hasStar) = true
    · rw [ite_eq_left hc] at hs ⊢
      exact gen hs
    · rw [ite_eq_right hc] at hs ⊢
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      have hsp : (Exprs.cons t1 (.cons t2 .nil)).starPos = none := by
        cases t1 <;> cases t2 <;> first | rfl | cases hc3
      have ev : evalS O n sc (.assign (.cons (.tuple (.cons t1 (.cons t2 .nil))) .nil)
          (.tuple (.cons e1 (.cons e2 .nil)))) cur L s = (do
            let a ← lift fun L => (evalE O n sc e1).val L cur
            let b ← lift fun L => (evalE O n sc e2).val L cur
            store O n sc t1 a cur
            store O n sc t2 b cur
            pure .go : SM X S (Flow X)) L s := by
        rw [evalS]
        simp only [bind, lift, evalE, EvE.of, hc2, Bool.false_eq_true, ↓reduceIte, evalEs, pure]
        generalize (evalE O n sc e1).val L cur s = r
        rcases r with _ | ⟨_ | a, s1⟩ <;> try rfl
        dsimp only
        generalize (evalE O n sc e2).val L cur s1 = r
        rcases r with _ | ⟨_ | b, s2⟩ <;> try rfl
        simp only [storeEach, store, hsp, bind, lift, prim, Exprs.count, Ops.unpackOf, storeAll, pure]
        simp only [List.length_cons, List.length_nil, ite_true, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        generalize store O n sc t1 a cur L s2 = r
        rcases r with _ | ⟨_ | _, L3, s3⟩ <;> try rfl
        dsimp only
        generalize store O n sc t2 b cur L3 s3 = r
        rcases r with _ | ⟨_ | _, L3, s3⟩ <;> rfl
      rw [ev]
      have s1 := (cE_pre e1 sc).val.sfx.trans hs
      have s2 := (cE_pre e2 sc).val.sfx.trans s1
      refine SimM.lift_bind (abs O C) ((simE e1 sc).val hs hd hh) (fun _ _ => rfl) fun a s' _ => ?_
      refine SimM.lift_bind (abs O C) ((simE e2 sc).val s1 (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
      cases hp : plainNames sc t1 t2 with
      | none =>
        simp only [hp] at s2 ⊢
        refine SimM.step (abs O C) s_swap ?_
        refine SimM.bind (abs O C) (simStore t1 sc (sfx1 s2) (congrArg (· + 1) hd) hh.succ)
          (fun _ _ _ => thr_cons (hd ▸ hh)) ?_
        rintro - L s c' - rfl
        refine SimM.bind (abs O C) (simStore t2 sc ((cT_pre t1 sc).sfx.trans (sfx1 s2)) hd hh)
          (fun _ _ _ => rfl) ?_
        rintro - L s c' - rfl
        exact .pure (.refl _ _) rfl
      | some p =>
        obtain ⟨x, y⟩ := p
        unfold plainNames at hp
        split at hp
        · split at hp
          · rename_i x' y' hx hy
            split at hp
            · cases hp
            · rename_i hxy
              cases hp
              have e3 : (L.set y (some b)).set x (some a) = (L.set x (some a)).set y (some b) := by
                funext w
                by_cases h1 : w = x
                · by_cases h2 : w = y
                  · exact absurd (h1.symm.trans h2) hxy
                  · simp [Env.set, h1, hxy]
                · by_cases h2 : w = y
                  · simp [Env.set, h2]
                    exact fun e => absurd e.symm hxy
                  · simp [Env.set, h1, h2]
              have e4 : (do
                  store O n sc (.name x) a cur
                  store O n sc (.name y) b cur
                  pure .go : SM X S (Flow X)) L s' =
                  some (.ok .go, (L.set x (some a)).set y (some b), s') := by
                simp only [store, bind, Ops.bindName, hx, hy, pure]
              rw [e4]
              refine ⟨_, ⟨2, rfl⟩, ?_⟩
              show Cfg.run k _ = Cfg.run k _
              rw [← e3]
          · cases hp
        · cases hp
  · rename_i t kd elt gens
    split at hs
    · rename_i hk h1 h2
      have ht : t ∉ gens.targets := by simpa using h1
      rw [evalS]
      refine SimM.lift_bind (abs O C) (compAssign_ok sc t kd elt gens (by simp [h2]) ht hs hd hh)
        (fun _ _ => rfl) fun v s' _ => ?_
      simp only [storeEach, store, bind, Ops.bindName, hk, pure]
      exact ⟨_, .refl _ _, rfl⟩
    · exact gen hs
  · exact gen hs

theorem try_eq (sc : Scope) (body orelse fin : Stmts) (hs : Handlers)
    (cur : Option (Val X)) : evalS O n sc (.try_ body hs orelse fin) cur =
      (let inner := match hs with
        | .nil => evalSs O n sc body cur
        | hs => tryExcept (evalSs O n sc body cur) (fun e => evalHs O n sc hs e)
            (evalSs O n sc orelse cur)
      match fin with
      | .nil => inner
      | fin => tryFinally cur inner (fun c => evalSs O n sc fin c)) := by
  cases hs <;> cases fin <;> rfl

theorem try_ceq (sc : Scope) (body orelse fin : Stmts) (hs : Handlers) :
    cS sc (.try_ body hs orelse fin) =
      (let inner : CoS := match hs with
        | .nil => cSs sc body
        | hs => exceptCode (cSs sc body) (cHs sc hs) (cSs sc orelse)
      match fin with
      | .nil => inner
      | fin => finallyCode inner (cSs sc fin)) := by
  cases hs <;> cases fin <;> rfl

theorem fail_withL {mk : S → PData X S} {r : Except (Val X) (Val X) × S} :
    ((fail mk r).withL L : Act (Data X S) X S) =
      fail (fun s => ⟨(mk s).stk, L, (mk s).cur, (mk s).s⟩) r := by
  obtain ⟨a, b⟩ := r
  cases a <;> rfl

mutual
theorem simS : ∀ (st : Stmt) (sc : Scope), StmtOk O C n (evalS O n sc st) (cS sc st)
  | .assign ts e, sc => assign_ok sc ts e
  | .expr e, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    by_cases hc : ∃ c, e = .const c
    · obtain ⟨c, rfl⟩ := hc
      exact ⟨_, .refl _ _, rfl⟩
    · rw [cS] at hs ⊢
      · rw [evalS]
        refine SimM.lift_bind (abs O C) ((simE e sc).val hs hd hh) (fun _ _ => rfl)
          fun v s' _ => ?_
        exact .pure ⟨1, rfl⟩ rfl
      · exact fun c x => hc ⟨c, x⟩
      · exact fun c x => hc ⟨c, x⟩
  | .aug t o e, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      rw [cS] at hs ⊢
      rw [evalS]
      have s1 := (loadName_pre sc x).sfx.trans hs
      have s2 := sfx1 ((cE_pre e sc).val.sfx.trans s1)
      refine SimM.lift_bind (abs O C) loadName_ok (fun _ _ => rfl) fun a s' _ => ?_
      refine SimM.lift_bind (abs O C) ((simE e sc).val s1 (congrArg (· + 1) hd) hh.succ)
        (fun _ _ => thr_cons (hd ▸ hh)) fun b s' _ => ?_
      refine SimM.lift_bind (abs O C) (call_ok (stk := stk) rfl) (fun _ _ => rfl) fun r s' _ => ?_
      refine SimM.bind (abs O C) (bindName_ok s2) (fun _ _ _ => rfl) ?_
      rintro - L s c' - rfl
      exact .pure (.refl _ _) rfl
    · by_cases h2 : ∃ w a, t = .attr w a
      · obtain ⟨w, a, rfl⟩ := h2
        rw [cS] at hs ⊢
        rw [evalS]
        have s1 := (cE_pre w sc).val.sfx.trans hs
        refine SimM.lift_bind (abs O C) ((simE w sc).val hs hd hh) (fun _ _ => rfl) fun ow s' _ => ?_
        refine SimM.step (abs O C) s_copy ?_
        refine SimM.lift_bind (abs O C) (call_ok (stk := .val ow :: stk) rfl)
          (fun _ _ => thr_cons (hd ▸ hh)) fun v s' _ => ?_
        refine SimM.lift_bind (abs O C) ((simE e sc).val (sfx1 (sfx1 s1)) (congrArg (· + 2) hd)
          hh.succ.succ) (fun _ _ => thr_app (hd ▸ hh) [_, _]) fun b s' _ => ?_
        refine SimM.lift_bind (abs O C) (call_ok (stk := .val ow :: stk) rfl)
          (fun _ _ => thr_cons (hd ▸ hh)) fun r s' _ => ?_
        refine SimM.step (abs O C) s_swap ?_
        refine SimM.lift_bind (abs O C) (drop_ok (stk := stk) rfl) (fun _ _ => rfl) fun _ s' _ => ?_
        exact .pure (.refl _ _) rfl
      · have h1' : ∀ x, t = .name x → False := fun x e => hx ⟨x, e⟩
        have h2' : ∀ w a, t = .attr w a → False := fun w a e => h2 ⟨w, a, e⟩
        rw [cS] at hs ⊢
        · rw [evalS]
          · exact SimM.stop hs
          · exact h1'
          · exact h2'
        all_goals first | exact h1' | exact h2'
  | .ite c a b, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cS] at hs ⊢
    rw [evalS]
    dsimp only at hs ⊢
    have s1 := ((cE_pre c sc).cond false).sfx.trans hs
    have s2 := sfx1 ((cSs_pre a sc).sfx.trans s1)
    have s3 := (cSs_pre b sc).sfx.trans s2
    refine SimM.lift_bind (abs O C) ((simE c sc).cond hs hd hh) (fun _ _ => rfl) fun t s' _ => ?_
    cases t with
    | true =>
      refine (simSs a sc s1 hd hh).after ?_ fun _ _ _ => rfl
      intro fl L s c' _ hc
      cases fl with
      | go =>
        subst hc
        exact ⟨.run k ⟨stk, L, cur, s⟩, ⟨1, by
          show Cfg.run (lab C k.length) _ = _; rw [lab_suffix s3]⟩, rfl⟩
      | ret v => exact ⟨c', .refl _ _, hc⟩
    | false =>
      show SimM _ _ _ (.run (lab C _) _) _ _
      rw [lab_suffix s2]
      exact simSs b sc s2 hd hh
  | .forIn t it body, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cS] at hs ⊢
    rw [evalS]
    dsimp only at hs ⊢
    let F : Nat → Option Hd × Nat × {b : List Block // shape b = shape bs} → Cd → Cd :=
      fun l a k => ji a.1 .forIter k.length :: cT sc t a.1 (a.2.1 + 1)
        (cSs sc body a.1 (a.2.1 + 1) (.loop a.1 :: a.2.2.1) (jmp l :: k))
    have pF : Pre (fun (a : Nat × Option Hd × Nat × {b : List Block // shape b = shape bs}) k =>
        F a.1 a.2 k) := by
      refine .cons _ ((cT_pre t sc).at _ _ ?_)
      exact (cSs_pre body sc).at _ _ _ (1 :: shape bs) (fun a _ => congrArg (1 :: ·) a.2.2.2.2)
        (.cons _ .id)
    have s0 := (cE_pre it sc).val.sfx.trans hs
    have s1 : fixHead (fun l => F l (h, d, ⟨bs, rfl⟩) k) <:+ C := sfx1 s0
    refine SimM.lift_bind (abs O C) ((simE it sc).val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
    refine SimM.lift_bind (abs O C) (call_ok (stk := stk) rfl) (fun _ _ => rfl) fun i s' _ => ?_
    show SimM _ _ _ (.run (fixHead (fun l => F l (h, d, ⟨bs, rfl⟩) k)) _) _ _
    unfold fixHead at s1 ⊢
    dsimp only at s1 ⊢
    generalize hl : (F 0 (h, d, ⟨bs, rfl⟩) k).length = l at s1 ⊢
    have hlen : (F l (h, d, ⟨bs, rfl⟩) k).length = l := by
      rw [← hl]; exact fixHead_length pF (h, d, ⟨bs, rfl⟩) k
    have hlab : lab C l = F l (h, d, ⟨bs, rfl⟩) k := by
      have h9 := lab_suffix s1; rwa [hlen] at h9
    have s2 : k <:+ C := (Pre.suffix pF (l, h, d, ⟨bs, rfl⟩) k).trans s1
    have s3 := sfx1 s1
    have s4 := (cT_pre t sc).sfx.trans s3
    refine (loop_ok (Q := fun v L s c' => RetAt C bs stk cur v L s c') rfl s2 (hd ▸ hh) ?_ n
      (Nat.le_refl n) L s').imp ?_ (fun _ _ _ => rfl)
    · intro x L s
      refine SimM.bind (abs O C) (simStore t sc s3 (congrArg (· + 1) hd) hh.succ)
        (fun _ _ _ => rfl) ?_
      rintro - L s c' - rfl
      refine (simSs body sc s4 (congrArg (· + 1) hd) hh.succ).after ?_ fun _ _ _ => rfl
      intro fl L s c' _ hc
      cases fl with
      | go =>
        subst hc
        exact ⟨_, ⟨1, rfl⟩, by show Cfg.run (lab C l) _ = _; rw [hlab]⟩
      | ret v => exact loop_ret hc
    · intro fl L s c' _ hc
      cases fl with
      | go => exact hc
      | ret r => exact hc
  | .with_ items body, sc => by
    rw [evalS.eq_def, cS]
    exact simWith items sc (cSs_pre body sc) (simSs body sc)
  | .try_ body hs orelse fin, sc => by
    have h1 : StmtOk O C n (evalSs O n sc body) (cSs sc body) := simSs body sc
    have h2 : StmtOk O C n (evalSs O n sc orelse) (cSs sc orelse) := simSs orelse sc
    have h3 : StmtOk O C n (evalSs O n sc fin) (cSs sc fin) := simSs fin sc
    have p4 := cHs_pre hs sc
    -- the part without `finally`
    let ev : Option (Val X) → SM X S (Flow X) := fun cur =>
      tryExcept (evalSs O n sc body cur) (fun e => evalHs O n sc hs e) (evalSs O n sc orelse cur)
    have hi : StmtOk O C n ev (exceptCode (cSs sc body) (cHs sc hs) (cSs sc orelse)) := by
      intro h d bs k stk L cur s hs' hd hh
      have hk : lab C k.length = k := lab_suffix ((except_pre (cSs_pre body sc) (cSs_pre orelse sc)
        p4).sfx.trans hs')
      exact tryExcept_ok (cSs_pre body sc) (cSs_pre orelse sc) p4 hs' hd hh
        (fun hs hh => h1 hs hd hh) (fun hs => h2 hs hd hh)
        fun hs1 hc1 hc2 hc3 => simHs hs sc hk hd hs1 hh hc1 hc2 hc3
    have hx : StmtOk O C n (evalS O n sc (.try_ body hs orelse fin))
        (cS sc (.try_ body hs orelse fin)) := by
      have fin_ok : ∀ {ev : Option (Val X) → SM X S (Flow X)} {cd : CoS}, PS cd →
          StmtOk O C n ev cd → StmtOk O C n
            (fun cur => tryFinally cur (ev cur) (fun c => evalSs O n sc fin c))
            (finallyCode cd (cSs sc fin)) := by
        intro ev cd p hev h d bs k stk L cur s hs' hd hh
        exact tryFinally_ok p (cSs_pre fin sc) hs' hd hh (fun hs hh => hev hs hd hh) h3
      rw [show evalS O n sc (.try_ body hs orelse fin) = _ from
        funext fun cur => try_eq sc body orelse fin hs cur, try_ceq]
      cases hs with
      | nil =>
        cases fin with
        | nil => dsimp only; exact @h1
        | cons f fs => dsimp only; exact @fin_ok _ _ (cSs_pre body sc) @h1
      | cons t x b r =>
        cases fin with
        | nil => dsimp only; exact @hi
        | cons f fs =>
          dsimp only
          exact @fin_ok _ _ (except_pre (cSs_pre body sc) (cSs_pre orelse sc) p4) @hi
    exact hx
  | .raise e c, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    by_cases h1 : e = .absent
    · subst h1
      rw [cS] at hs ⊢
      cases cur with
      | some x => rw [evalS]; exact ⟨1, rfl⟩
      | none =>
        rw [evalS]
        exact raise_ok (by simp [cstep, pi, exec, pexec, takeVals, fail_withL])
    · by_cases h2 : c = .absent
      · subst h2
        rw [cS] at hs ⊢
        · rw [evalS]
          · refine SimM.lift_bind (abs O C) ((simE e sc).val hs hd hh) (fun _ _ => rfl)
              fun v s' _ => ?_
            exact raise_ok (by simp [cstep, pi, exec, pexec, takeVals, fail_withL])
          · exact h1
        all_goals exact h1
      · rw [cS] at hs ⊢
        · rw [evalS]
          · have s1 := (cE_pre e sc).val.sfx.trans hs
            refine SimM.lift_bind (abs O C) ((simE e sc).val hs hd hh) (fun _ _ => rfl)
              fun v s' _ => ?_
            refine SimM.lift_bind (abs O C) ((simE c sc).val s1 (congrArg (· + 1) hd) hh.succ)
              (fun _ _ => thr_cons (hd ▸ hh)) fun w s' _ => ?_
            exact raise_ok (by simp [cstep, pi, exec, pexec, takeVals, fail_withL])
          · exact h1
          · exact h2
        all_goals first | exact h1 | exact h2
  | .ret e, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cS] at hs ⊢
    rw [evalS]
    dsimp only at hs ⊢
    cases hc : constOf e with
    | some c =>
      simp only [hc] at hs ⊢
      have h1 := constOf_ok (O := O) (n := n) e c hc sc L cur s
      have e1 : (do
          let v ← lift fun L => (evalE O n sc e).val L cur
          pure (.ret v) : SM X S (Flow X)) L s = some (.ok (.ret (constVal c)), L, s) := by
        simp only [bind, lift, h1, pure]
      rw [e1]
      exact ⟨_, .refl _ _, some c, k, hs, rfl, rfl⟩
    | none =>
      simp only [hc] at hs ⊢
      refine SimM.lift_bind (abs O C) ((simE e sc).val hs hd hh) (fun _ _ => rfl) fun v s' _ => ?_
      exact .pure (.refl _ _) ⟨none, k, (cE_pre e sc).val.sfx.trans hs, rfl⟩
  | .pass, sc => fun _ _ _ => ⟨_, .refl _ _, rfl⟩
  | .def_ id x ps ds body, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cS] at hs ⊢
    rw [evalS.eq_def]
    dsimp only at hs ⊢
    cases ds with
    | nil =>
      refine SimM.lift_bind (abs O C) (makeFun_ok (hd ▸ hh)) (fun _ _ => rfl) fun f s' _ => ?_
      have s1 := (Pre.suffix (cFun_pre (A := Unit) id _ (fun _ _ => h) .id) () _).trans hs
      refine SimM.bind (abs O C) (bindName_ok s1) (fun _ _ _ => rfl) ?_
      rintro - L s c' - rfl
      exact .pure (.refl _ _) rfl
    | cons d1 ds =>
      have s1 := (cE_pre _ sc).val.sfx.trans hs
      have s2 := sfx1 ((Pre.suffix (cFun_pre (A := Unit) id _ (fun _ _ => h) .id) () _).trans s1)
      have key : SimM (cstep O C) n ((do
          let d ← lift fun L => (evalE O n sc (.tuple (.cons d1 ds))).val L cur
          let f ← lift fun L => O.makeFun id ((Src.fn ps body).closure sc.all) L cur
          lift fun _ => O.call (.setFunAttr 1) [d, f] cur : SM X S (Val X)) L s)
          (.run ((cE sc (.tuple (.cons d1 ds))).val h d
            (cFun id ((Src.fn ps body).closure sc.all) h (pi h (.op (.setFunAttr 1) 2) ::
              setName sc x h d k))) ⟨stk, L, cur, s⟩)
          (fun f L s c' => c' = .run (setName sc x h d k) ⟨.val f :: stk, L, cur, s⟩)
          (thr C h stk cur) := by
        refine SimM.lift_bind (abs O C) ((simE _ sc).val hs hd hh) (fun _ _ => rfl) fun dv s' _ => ?_
        refine SimM.lift_bind (abs O C) (makeFun_ok (stk := .val dv :: stk) (by subst hd; exact hh.succ))
          (fun _ _ => thr_cons (hd ▸ hh)) fun f s' _ => ?_
        exact SimM.lift_tail (abs O C) (call_ok (stk := stk) rfl) (fun _ _ => rfl)
          fun _ _ => rfl
      refine SimM.bind (abs O C) key (fun _ _ _ => rfl) ?_
      rintro f L s c' - rfl
      refine SimM.bind (abs O C) (bindName_ok s2) (fun _ _ _ => rfl) ?_
      rintro - L s c' - rfl
      exact .pure (.refl _ _) rfl

theorem simSs : ∀ (ss : Stmts) (sc : Scope), StmtOk O C n (evalSs O n sc ss) (cSs sc ss)
  | .nil, _ => fun _ _ _ => ⟨_, .refl _ _, rfl⟩
  | .cons st ss, sc => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cSs] at hs ⊢
    rw [evalSs]
    refine SimM.bind (abs O C) (simS st sc hs hd hh) (fun _ _ _ => rfl) ?_
    intro fl L s c' _ hc
    cases fl with
    | go => subst hc; exact simSs ss sc ((cS_pre st sc).sfx.trans hs) hd hh
    | ret v => exact .pure (.refl _ _) hc

theorem simWith : ∀ (is : Items) (sc : Scope) {ev : Option (Val X) → SM X S (Flow X)} {cd : CoS},
    PS cd → StmtOk O C n ev cd →
    StmtOk O C n (fun cur => evalWith O n sc is (ev cur) cur) (cWith sc is cd)
  | .nil, _, _, _, _, hb => hb
  | .cons c t rest, sc, ev, cd, pc, hb => by
    rename_i h d bs k stk L cur s
    intro hs hd hh
    rw [cWith] at hs ⊢
    dsimp only at hs ⊢
    rw [evalWith]
    have ih : StmtOk O C n (fun cur => evalWith O n sc rest (ev cur) cur) (cWith sc rest cd) :=
      simWith rest sc pc hb
    have pin : PS (fun h d bs k => (match t with
        | .absent => (pi h .pop :: ·)
        | t => cT sc t h d) (cWith sc rest cd h d bs k)) := by
      intro sh
      have := cWith_pre rest sc pc sh
      cases t <;> first | exact .cons _ this | exact (cT_pre _ sc).at _ _ this
    refine SimM.lift_bind (abs O C) ((simE c sc).val hs hd hh) (fun _ _ => rfl) fun m s' _ => ?_
    refine withCode_ok (m := m) (evi := fun v => (do
        let _ ← (match t with
          | .absent => pure ()
          | t => store O n sc t v cur : SM X S Unit)
        evalWith O n sc rest (ev cur) cur)) pin ?_ ((cE_pre c sc).val.sfx.trans hs) hd hh
    intro h bs k x v L s hs hh
    by_cases ht : t = .absent
    · subst ht
      exact SimM.step (abs O C) s_pop (ih (stk := .val x :: stk) (sfx1 hs) (congrArg (· + 1) hd) hh)
    · have e1 : ∀ K, (match t with
          | .absent => (pi h .pop :: ·)
          | t => cT sc t h (d + 1)) K = cT sc t h (d + 1) K := by
        intro K; cases t <;> first | rfl | exact absurd rfl ht
      have e2 : (match t with
          | .absent => pure ()
          | t => store O n sc t v cur : SM X S Unit) = store O n sc t v cur := by
        cases t <;> first | rfl | exact absurd rfl ht
      rw [e1] at hs ⊢
      rw [e2]
      refine SimM.bind (abs O C) (simStore t sc hs (congrArg (· + 1) hd) hh) (fun _ _ _ => rfl) ?_
      rintro - L s c' - rfl
      exact ih ((cT_pre t sc).sfx.trans hs) (congrArg (· + 1) hd) hh

theorem simHs : ∀ (hs : Handlers) (sc : Scope) {lend : Nat} {h hc : Option Hd} {d : Nat} {K : Cd}
    {stk : List (Item X)} {cur : Option (Val X)} {e : Val X} {L : Env X} {s : S} {bs : List Block}
    {k : Cd}, lab C lend = k → stk.length = d →
    cHs sc hs lend h hc d K <:+ C → HOk h d → HOk hc (d + 1) →
    (∀ zs e' L s, Star (cstep O C) (thr C hc (zs ++ .saved cur :: stk) (some e) e' L s)
      (thr C h stk cur e' L s)) →
    (∀ L s, Star (cstep O C) (.run K ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
      (thr C h stk cur e L s)) →
    SimM (cstep O C) n (evalHs O n sc hs e L s)
      (.run (cHs sc hs lend h hc d K) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
      (Ends C bs k stk cur) (thr C h stk cur)
  | .nil, _ => fun _ _ _ _ _ _ hK => hK _ _
  | .cons t x body rest, sc => by
    rename_i lend h hc d K stk cur e L s bs k
    intro hlend hd hs hh hhc hclean hK
    have hbody : StmtOk O C n (evalSs O n sc body) (cSs sc body) := simSs body sc
    have hrest : ∀ (L : Env X) (s : S), cHs sc rest lend h hc d K <:+ C →
        SimM (cstep O C) n (evalHs O n sc rest e L s)
          (.run (cHs sc rest lend h hc d K) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
          (Ends C bs k stk cur) (thr C h stk cur) := fun L s hs =>
      simHs rest sc hlend hd hs hh hhc hclean hK
    rw [cHs] at hs ⊢
    rw [evalHs.eq_def]
    dsimp only at hs ⊢
    generalize hnext : cHs sc rest lend h hc d K = next at hs ⊢ hrest
    -- the body of the clause, once the exception matches
    obtain ⟨B, hB⟩ : ∃ B, (match (generalizing := false) x with
        | none => pi hc .pop :: cSs sc body hc (d + 1) [.stop] (pi h .popExc :: jmp lend :: next)
        | some x =>
          match (generalizing := false) sc.kind x with
          | .fast =>
            li hc .setV x :: cSs sc body (some ⟨(pi hc (.const .none) :: li hc .setV x ::
              li hc .del x :: pi hc (.reraise 1) :: next).length, d + 1, true⟩) (d + 1) [.stop]
              (pi h .popExc :: pi h (.const .none) :: li h .setV x :: li h .del x ::
                jmp lend :: pi hc (.const .none) :: li hc .setV x :: li hc .del x ::
                pi hc (.reraise 1) :: next)
          | _ => spin next) = B := ⟨_, rfl⟩
    have hd1 : (Item.saved cur :: stk).length = d + 1 := congrArg (· + 1) hd
    have hbn : B <:+ C → next <:+ C := by
      intro hBs
      rw [← hB] at hBs
      cases x with
      | none => exact sfx1 (sfx1 ((cSs_pre body sc).sfx.trans (sfx1 hBs)))
      | some x =>
        dsimp only at hBs
        split at hBs
        · exact sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1 (sfx1
            ((cSs_pre body sc).sfx.trans (sfx1 hBs))))))))))
        · exact sfx1 hBs
    have hbd : ∀ (L : Env X) (s : S), B <:+ C → SimM (cstep O C) n ((match x with
          | none => noRet (evalSs O n sc body (some e))
          | some x => O.bindFor sc x e (noRet (evalSs O n sc body (some e)))) L s)
        (.run B ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur) := by
      intro L s hBs
      subst hB
      cases x with
      | none =>
        refine SimM.step (abs O C) s_pop ?_
        refine (((noRet_ok (hbody (sfx1 hBs) hd1 hhc)).err (er' := thr C h stk cur)
          fun e' L s => hclean [] e' L s)).after ?_ fun _ _ _ => rfl
        rintro fl L s c' - ⟨rfl, rfl⟩
        exact ⟨_, ⟨2, rfl⟩, by
          show Cfg.run (lab C lend) _ = Cfg.run k _; rw [hlend]⟩
      | some x =>
        dsimp only at hBs ⊢
        unfold Ops.bindFor
        cases hx : sc.kind x with
        | fast =>
          simp only [hx] at hBs ⊢
          have s1 := sfx1 hBs
          have s2 := (cSs_pre body sc).sfx.trans s1
          have s3 := sfx1 (sfx1 (sfx1 (sfx1 (sfx1 s2))))
          have hin := noRet_ok (hbody (L := L.set x (some e)) (cur := some e) (s := s)
            (stk := .saved cur :: stk) s1 hd1 (HOk.some (Nat.le_refl _)))
          refine SimM.step (abs O C) s_setV ?_
          simp only [bind, Ops.bindName, hx]
          have hdel : ∀ (h : Option Hd) (rest : Cd) (st : List (Item X)) (cu : Option (Val X))
              (L : Env X) (s : S), Star (cstep O C)
              (.run (pi h (.const .none) :: li h .setV x :: li h .del x :: rest) ⟨st, L, cu, s⟩)
              (.run rest ⟨st, L.set x none, cu, s⟩) := by
            intro h rest st cu L s
            refine Star.head (s_const _) (Star.head s_setV (Star.head
              (s_del (v := .lit .none) (by simp [Env.set, constVal])) ?_))
            rw [set_set]
            exact .refl _ _
          match hr : noRet (evalSs O n sc body (some e)) (L.set x (some e)) s with
          | none => rw [hr] at hin; exact hin
          | some (.ok fl, L', s') =>
            rw [hr] at hin
            obtain ⟨c', hc1, rfl, rfl⟩ := hin
            refine ⟨.run k ⟨stk, L'.set x none, cur, s'⟩, hc1.trans (Star.head s_popExc
              ((hdel _ _ _ _ _ _).trans ⟨1, ?_⟩)), rfl⟩
            show Cfg.run (lab C lend) _ = _
            rw [hlend]
          | some (.error e', L', s') =>
            rw [hr] at hin
            have hin : Star _ _ _ := hin
            rw [thr_some hd1, lab_suffix s3] at hin
            exact hin.trans ((hdel _ _ _ _ _ _).trans
              (Star.head s_reraise1 (hclean [.lasti] e' _ s')))
        | cell => simp only [hx] at hBs ⊢; exact SimM.stop hBs
        | global => simp only [hx] at hBs ⊢; exact SimM.stop hBs
    have key : ∀ (b : Bool) (L : Env X) (s : S), B <:+ C → SimM (cstep O C) n
        ((if b then (match x with
          | none => noRet (evalSs O n sc body (some e))
          | some x => O.bindFor sc x e (noRet (evalSs O n sc body (some e))))
          else evalHs O n sc rest e) L s)
        (.run (if b = false then next else B) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
        (Ends C bs k stk cur) (thr C h stk cur) := by
      intro b L s hBs
      cases b with
      | true => exact hbd L s hBs
      | false => exact hrest L s (hbn hBs)
    have gen : (cE sc t).val hc (d + 2) (pi hc .excMatch ::
          ji hc (.pjump false) next.length :: B) <:+ C →
        SimM (cstep O C) n ((do
          let hit ← (do
            let c ← lift fun L => (evalE O n sc t).val L (some e)
            lift fun _ => prim (O.test .excMatch [e, c] (some e)) : SM X S Bool)
          if hit then (match x with
            | none => noRet (evalSs O n sc body (some e))
            | some x => O.bindFor sc x e (noRet (evalSs O n sc body (some e))))
            else evalHs O n sc rest e : SM X S (Flow X)) L s)
          (.run ((cE sc t).val hc (d + 2) (pi hc .excMatch ::
            ji hc (.pjump false) next.length :: B)) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
          (Ends C bs k stk cur) (thr C h stk cur) := by
      intro hs
      have s1 := (cE_pre t sc).val.sfx.trans hs
      have s2 := sfx1 (sfx1 s1)
      have h1 : SimM (cstep O C) n ((do
            let c ← lift fun L => (evalE O n sc t).val L (some e)
            lift fun _ => prim (O.test .excMatch [e, c] (some e)) : SM X S Bool) L s)
          (.run ((cE sc t).val hc (d + 2) (pi hc .excMatch ::
            ji hc (.pjump false) next.length :: B)) ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
          (fun b L s c' => c' = .run (if b = false then next else B)
            ⟨.val e :: .saved cur :: stk, L, some e, s⟩) (thr C h stk cur) := by
        refine SimM.lift_bind (abs O C) (((simE t sc).val hs (congrArg (· + 2) hd) hhc.succ).err
          (er' := fun e' s => thr C h stk cur e' L s) fun e' s => hclean [.val e] e' L s)
          (fun _ _ => rfl) fun c s' _ => ?_
        refine SimM.lift_tail (abs O C) (((excMatch_ok (stk := .saved cur :: stk) (by rw [hd1]; exact hhc)).err
          (er' := fun e' s => thr C h stk cur e' L s) fun e' s => hclean [] e' L s).after
          (ok' := fun b s => .run (if b = false then next else B)
            ⟨.val e :: .saved cur :: stk, L, some e, s⟩)
          (fun b s _ => ⟨1, s_pjump.trans (by rw [lab_suffix (hbn s2)])⟩) (fun _ _ => rfl))
          (fun _ _ => rfl) fun _ _ => rfl
      refine SimM.bind (abs O C) h1 (fun _ _ _ => rfl) ?_
      rintro b L s c' - rfl
      exact key b L s s2
    cases t with
    | absent =>
      have h9 := key true L s (by rw [← hB]; exact hs)
      rw [← hB] at h9
      exact h9
    | _ =>
      have h9 := gen (by rw [← hB]; exact hs)
      rw [← hB] at h9
      exact h9
end

end PyBC
