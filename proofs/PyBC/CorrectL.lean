/-
Lemmas for loops, comprehensions, comparisons and dictionary displays.
-/
import PyBC.CorrectE
set_option autoImplicit false
namespace PyBC

variable {A B X S P : Type}

theorem SimM.mono {f : Cfg P X S → Cfg P X S} (hf : Absorb f) {m n : Nat} (hm : m ≤ n)
    {r : Option (Except (Val X) A × Env X × S)} {c : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er : Val X → Env X → S → Cfg P X S}
    (h : SimM f n r c ok er) : SimM f m r c ok er := by
  match r, h with
  | none, h => exact Busy.mono hf h hm
  | some (.ok _, _, _), h => exact h
  | some (.error _, _, _), h => exact h

theorem SimM.succ {f : Cfg P X S → Cfg P X S} {m : Nat}
    {r : Option (Except (Val X) A × Env X × S)} {c c' : Cfg P X S}
    {ok : A → Env X → S → Cfg P X S → Prop} {er : Val X → Env X → S → Cfg P X S}
    (hc : f c = c') (h : SimM f m r c' ok er) : SimM f (m + 1) r c ok er := by
  match r, h with
  | none, h => exact Busy.succ hc h
  | some (.ok _, _, _), ⟨c2, h2, h3⟩ => exact ⟨c2, Star.head hc h2, h3⟩
  | some (.error _, _, _), h => exact Star.head hc h

variable {O : Ops X S} {C : Cd} {n : Nat} {h : Option Hd} {k : Cd} {stk : List (Item X)}
  {cur : Option (Val X)}

/-- A loop whose body returns to the head `hd`. `Q` describes where a `return` ends up. -/
theorem loop_ok {hd bc : Cd} {it : Val X} {body : Val X → SM X S (Flow X)}
    {Q : Val X → Env X → S → Cfg Cd X S → Prop}
    (hhd : hd = ji h .forIter k.length :: bc) (hk : k <:+ C) (hh : HOk h stk.length)
    (hb : ∀ v L s, SimM (cstep O C) n (body v L s)
      (.run bc ⟨.val v :: .val it :: stk, L, cur, s⟩)
      (fun fl L s c' => match fl with
        | .go => c' = .run hd ⟨.val it :: stk, L, cur, s⟩
        | .ret r => Q r L s c') (thr C h (.val it :: stk) cur)) :
    ∀ m, m ≤ n → ∀ L s, SimM (cstep O C) m (O.loop cur it body m L s)
      (.run hd ⟨.val it :: stk, L, cur, s⟩)
      (fun fl L s c' => match fl with
        | .go => c' = .run k ⟨stk, L, cur, s⟩
        | .ret r => Q r L s c') (thr C h stk cur)
  | 0, _, L, s => rfl
  | m + 1, hm, L, s => by
    cases hr : O.next it cur s with
    | mk r s' =>
      cases r with
      | error e =>
        have h1 : O.loop cur it body (m + 1) L s = some (.error e, L, s') := by
          simp only [Ops.loop, bind, lift, prim, hr]
        rw [h1]
        refine ⟨1, ?_⟩
        rw [← thr_cons (x := .val it) hh]
        subst hhd
        simp [steps, cstep, ji, exec, pexec, hr, Act.withL, Act.cfg, thr]
      | ok r =>
        cases r with
        | none =>
          have h1 : O.loop cur it body (m + 1) L s = some (.ok .go, L, s') := by
            simp only [Ops.loop, bind, lift, prim, hr, pure]
          rw [h1]
          refine ⟨_, ⟨1, rfl⟩, ?_⟩
          subst hhd
          simp [steps, cstep, ji, exec, pexec, hr, Act.withL, Act.cfg, lab_suffix hk]
        | some v =>
          have h1 : O.loop cur it body (m + 1) L s = (body v >>= fun fl => match fl with
              | .ret r => pure (.ret r)
              | .go => O.loop cur it body m) L s' := by
            simp only [Ops.loop, bind, lift, prim, hr]
            rfl
          rw [h1]
          refine SimM.succ (c' := .run bc ⟨.val v :: .val it :: stk, L, cur, s'⟩) ?_ ?_
          · subst hhd
            simp [cstep, ji, exec, pexec, hr, Act.withL, Act.cfg]
          refine SimM.bind (abs O C) ((hb v L s').mono (abs O C) (Nat.le_of_succ_le hm))
            (fun _ _ _ => thr_cons hh) ?_
          intro fl L' s'' c' _ hc
          cases fl with
          | go => subst hc; exact loop_ok hhd hk hh hb m (Nat.le_of_succ_le hm) L' s''
          | ret r => exact ⟨c', .refl _ _, hc⟩

/-! ### Computations that change only some variables -/

def Frame (xs : List Name) (m : SM X S A) : Prop :=
  ∀ L s r L' s', m L s = some (r, L', s') → ∀ y, y ∉ xs → L' y = L y

theorem Frame.lift {xs : List Name} (m : Env X → EM X S A) : Frame xs (lift m) := by
  intro L s r L' s' h y _
  unfold PyBC.lift at h
  cases hm : m L s with
  | none => simp [hm] at h
  | some p => simp only [hm, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]

theorem Frame.pure {xs : List Name} (a : A) : Frame xs (Pure.pure a : SM X S A) := by
  intro L s r L' s' h y _
  cases h; rfl

theorem Frame.stop {xs : List Name} : Frame xs (SM.stop : SM X S A) := by
  intro L s r L' s' h y _; cases h

theorem Frame.bind {xs : List Name} {m : SM X S A} {g : A → SM X S B} (hm : Frame xs m)
    (hg : ∀ a, Frame xs (g a)) : Frame xs (m >>= g) := by
  intro L s r L' s' h y hy
  match hr : m L s with
  | none => simp only [Bind.bind, hr] at h; cases h
  | some (.error e, L1, s1) =>
    simp only [Bind.bind, hr] at h; cases h; exact hm _ _ _ _ _ hr y hy
  | some (.ok a, L1, s1) =>
    simp only [Bind.bind, hr] at h
    rw [hg a _ _ _ _ _ h y hy, hm _ _ _ _ _ hr y hy]

theorem Frame.mono {xs ys : List Name} {m : SM X S A} (h : Frame xs m) (hs : ∀ y ∈ xs, y ∈ ys) :
    Frame ys m := fun L s r L' s' e y hy => h L s r L' s' e y fun hx => hy (hs y hx)

theorem Frame.loop {xs : List Name} {it : Val X} {body : Val X → SM X S (Flow X)}
    (hb : ∀ v, Frame xs (body v)) : ∀ m, Frame xs (O.loop cur it body m)
  | 0 => .stop
  | m + 1 => by
    unfold Ops.loop
    refine .bind (.lift _) fun r => ?_
    cases r with
    | none => exact .pure _
    | some v =>
      refine .bind (hb v) fun fl => ?_
      cases fl with
      | go => exact Frame.loop hb m
      | ret r => exact .pure _

theorem Frame.bindName {sc : Scope} {x : Name} {v : Option (Val X)} :
    Frame [x] (O.bindName sc x v cur) := by
  intro L s r L' s' h y hy
  unfold Ops.bindName at h
  cases hk : sc.kind x with
  | fast =>
    simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    simp only [List.mem_singleton] at hy
    simp [Env.set, hy]
  | cell =>
    cases hx : L x with
    | some c => simp only [hk, hx, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
    | none => simp only [hk, hx] at h; exact Frame.lift _ _ _ _ _ _ h y hy
  | global => simp [hk] at h

/-! ### Saving and restoring variables -/

def itemOf : Option (Val X) → Item X
  | some v => .val v
  | none => .null

def clearAll (xs : List Name) (L : Env X) : Env X := fun y => if xs.contains y then none else L y

variable {L : Env X} {s : S}

theorem saves_ok : ∀ (xs : List Name), xs.Nodup → ∀ (L : Env X) (stk : List (Item X)),
    Star (cstep O C) (.run (saves h xs k) ⟨stk, L, cur, s⟩)
      (.run k ⟨xs.reverse.map (fun x => itemOf (L x)) ++ stk, clearAll xs L, cur, s⟩)
  | [], _, L, stk => ⟨0, rfl⟩
  | x :: xs, hn, L, stk => by
    have hx := (List.nodup_cons.mp hn).1
    refine Star.head (b := .run (saves h xs k) ⟨itemOf (L x) :: stk, L.set x none, cur, s⟩) ?_ ?_
    · cases hL : L x <;> simp [cstep, saves, li, exec, lexec, hL, Act.cfg, itemOf]
    · have ih := saves_ok xs (List.nodup_cons.mp hn).2 (L.set x none) (itemOf (L x) :: stk)
      have h1 : xs.reverse.map (fun y => itemOf ((L.set x none) y)) =
          xs.reverse.map (fun y => itemOf (L y)) := by
        refine List.map_congr_left fun y hy => ?_
        have : y ≠ x := fun e => hx (by rw [← e]; exact List.mem_reverse.mp hy)
        simp [Env.set, this]
      have h2 : clearAll xs (L.set x none) = clearAll (x :: xs) L := by
        funext y
        by_cases hy : y = x <;> simp [clearAll, Env.set, hy]
      rw [h1, h2] at ih
      simpa using ih

theorem restores_ok (L0 : Env X) : ∀ (ys : List Name) (L : Env X),
    Star (cstep O C) (.run (restores h ys k) ⟨ys.map (fun x => itemOf (L0 x)) ++ stk, L, cur, s⟩)
      (.run k ⟨stk, fun y => if ys.contains y then L0 y else L y, cur, s⟩)
  | [], L => ⟨0, rfl⟩
  | y :: ys, L => by
    refine Star.head (b := .run (restores h ys k)
      ⟨ys.map (fun x => itemOf (L0 x)) ++ stk, L.set y (L0 y), cur, s⟩) ?_ ?_
    · cases hL : L0 y <;> simp [cstep, restores, li, exec, lexec, hL, Act.cfg, itemOf]
    · have ih := restores_ok L0 ys (L.set y (L0 y))
      have h1 : (fun z => if ys.contains z then L0 z else (L.set y (L0 y)) z) =
          fun z => if (y :: ys).contains z then L0 z else L z := by
        funext z
        by_cases hz : z = y <;> simp [Env.set, hz]
      rw [h1] at ih
      exact ih

theorem swap_at (a b : Item X) (l : List (Item X)) {i : Nat} (hi : l.length = i) :
    cstep O C (.run (pi h (.swap i) :: k) ⟨a :: (l ++ b :: stk), L, cur, s⟩) =
      .run k ⟨b :: (l ++ a :: stk), L, cur, s⟩ := by
  subst hi
  simp [cstep, pi, exec, pexec, Act.withL, Act.cfg]

theorem mem_dedup (x : Name) : ∀ xs : List Name, x ∈ dedup xs ↔ x ∈ xs
  | [] => Iff.rfl
  | y :: ys => by
    simp only [dedup, List.mem_cons, List.mem_filter, mem_dedup x ys]
    by_cases h : x = y <;> simp [h]

theorem nodup_dedup : ∀ xs : List Name, (dedup xs).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [dedup, List.nodup_cons, List.mem_filter]
    exact ⟨by simp, (nodup_dedup ys).filter _⟩

theorem clearAll_dedup (xs : List Name) (L : Env X) :
    clearAll (dedup xs) L = fun x => if xs.contains x then none else L x := by
  funext y
  simp only [clearAll, List.contains_iff_mem, mem_dedup]

theorem HOk.some {l d m : Nat} {b : Bool} (hd : d ≤ m) : HOk (some ⟨l, d, b⟩) m := hd

/-- An inlined comprehension. `okc` is the configuration that its normal end `out` reaches. -/
theorem comp_ok {kd : CompKind} {ys : List Name} {z : Name} {first loops : CoV}
    {out : Option Hd → Cd → Cd} {d : Nat} {ev1 : EM X S (Val X)}
    {ev2 : Val X → Val X → SM X S (Flow X)} {okc : Val X → S → Cfg Cd X S}
    {xs : List Name} (hxs : dedup xs = ys ++ [z])
    (p1 : PV first) (p2 : PV loops) (p3 : Pre out)
    (hs : compCode kd (dedup xs) first loops out h d k <:+ C) (hd : stk.length = d)
    (h1 : ∀ K, first h d K <:+ C → Sim (cstep O C) n (ev1 s) (.run (first h d K) ⟨stk, L, cur, s⟩)
      (fun v s => .run K ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s))
    (h2 : ∀ i acc s hc sv K, loops hc (d + (dedup xs).length + 1) K <:+ C →
      sv.length = (dedup xs).length → HOk hc (d + (dedup xs).length + 1) →
      SimM (cstep O C) n (ev2 i acc (clearAll (dedup xs) L) s)
        (.run (loops hc (d + (dedup xs).length + 1) K)
          ⟨.val i :: .val acc :: (sv ++ stk), clearAll (dedup xs) L, cur, s⟩)
        (fun fl L s c' => fl = .go ∧ c' = .run K ⟨.val acc :: (sv ++ stk), L, cur, s⟩)
        (thr C hc (.val acc :: (sv ++ stk)) cur))
    (h3 : ∀ i acc, Frame xs (ev2 i acc))
    (h4 : ∀ K v L' s, (∀ y, y ∉ xs → L' y = L y) → (K = jmp k.length :: K.tail) → k <:+ C →
      Star (cstep O C) (.run (out h K)
        ⟨.val v :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk), L', cur, s⟩)
        (okc v s)) :
    Sim (cstep O C) n ((do
        let i0 ← ev1
        let acc ← O.call kd.new [] cur
        ownScope xs L (ev2 i0 acc)
        pure acc : EM X S (Val X)) s)
      (.run (compCode kd (dedup xs) first loops out h d k) ⟨stk, L, cur, s⟩)
      okc (fun e s => thr C h stk cur e L s) := by
  unfold compCode at hs ⊢
  dsimp only at hs ⊢
  generalize hclean : pi h (.swap 0) :: pi h .pop :: pi h (.swap ((dedup xs).length - 1)) ::
    restores h (dedup xs).reverse (pi h (.reraise 0) :: k) = clean at hs ⊢
  generalize hhc : (some ⟨clean.length, d + (dedup xs).length + 1, false⟩ : Option Hd) = hc
    at hs ⊢
  have hlen : (dedup xs).length - 1 = ys.length := by simp [hxs]
  have s1 := p1.sfx.trans hs
  have s2 := (Pre.suffix (saves_pre (A := Unit) (dedup xs) (fun _ _ => h) .id) () _).trans s1
  have s3 := sfx1 (sfx1 (sfx1 s2))
  have s4 := p2.sfx.trans s3
  have s5 : clean <:+ C := sfx1 ((Pre.suffix p3 h _).trans s4)
  have s6 : k <:+ C := by
    rw [← hclean] at s5
    exact sfx1 ((Pre.suffix (restores_pre (A := Unit) (dedup xs).reverse (fun _ _ => h) .id)
      () _).trans (sfx1 (sfx1 (sfx1 s5))))
  have hsv : (dedup xs).reverse.map (fun x => itemOf (L x)) ++ stk =
      itemOf (L z) :: (ys.reverse.map (fun x => itemOf (L x)) ++ stk) := by simp [hxs]
  -- the clean-up when an exception leaves the loops
  have hrep : ∀ (w : Val X) (e : Val X) (L' : Env X) (s : S), (∀ y, y ∉ xs → L' y = L y) →
      Star (cstep O C) (thr C hc
        (.val w :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk)) cur e L' s)
        (thr C h stk cur e L s) := by
    intro w e L' s hL
    rw [← hhc, thr_some (by simp [hxs, hd]; omega), lab_suffix s5, ← hclean]
    refine Star.head s_swap (Star.head s_pop (Star.head ?_ (Star.trans
      (restores_ok (h := h) (k := pi h (.reraise 0) :: k) (cur := cur) (s := s)
        (stk := .val e :: stk) L (dedup xs).reverse L') (Star.head s_reraise0 ?_))))
    · rw [hlen, swap_at _ _ _ (by simp)]
      simp [hxs]
    · refine ⟨0, ?_⟩
      have : (fun y => if (dedup xs).reverse.contains y then L y else L' y) = L := by
        funext y
        by_cases hy : y ∈ xs
        · simp [mem_dedup, hy]
        · simp [mem_dedup, hy, hL y hy]
      rw [this]; rfl
  refine Sim.bind (abs O C) (h1 _ hs) (fun _ _ => rfl) fun i0 s' _ => ?_
  refine Sim.star (abs O C) (saves_ok (dedup xs) (nodup_dedup xs) L (.val i0 :: stk)) ?_
  have hsw : cstep O C (.run (pi h (.swap ((dedup xs).length - 1)) :: pi hc (.op kd.new 0) ::
      pi hc (.swap 0) :: loops hc (d + (dedup xs).length + 1) (out h (jmp k.length :: clean)))
      ⟨(dedup xs).reverse.map (fun x => itemOf (L x)) ++ .val i0 :: stk,
        clearAll (dedup xs) L, cur, s'⟩) =
      .run (pi hc (.op kd.new 0) :: pi hc (.swap 0) ::
        loops hc (d + (dedup xs).length + 1) (out h (jmp k.length :: clean)))
      ⟨.val i0 :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk),
        clearAll (dedup xs) L, cur, s'⟩ := by
    have := swap_at (O := O) (C := C) (h := h) (k := pi hc (.op kd.new 0) :: pi hc (.swap 0) ::
        loops hc (d + (dedup xs).length + 1) (out h (jmp k.length :: clean)))
      (stk := stk) (L := clearAll (dedup xs) L) (cur := cur) (s := s')
      (itemOf (L z)) (.val i0) (ys.reverse.map (fun x => itemOf (L x))) (i := ys.length) (by simp)
    rw [hlen]
    simpa [hxs] using this
  refine Sim.step (abs O C) hsw ?_
  have hout : ∀ y, y ∉ xs → clearAll (dedup xs) L y = L y := by
    intro y hy; simp [clearAll, mem_dedup, hy]
  have hnew := call_ok (O := O) (C := C) (n := n) (o := kd.new) (m := 0) (args := [])
    (stk := .val i0 :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk))
    (stk' := .val i0 :: (ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: stk))
    (h := hc) (k := pi hc (.swap 0) ::
      loops hc (d + (dedup xs).length + 1) (out h (jmp k.length :: clean)))
    (L := clearAll (dedup xs) L) (cur := cur) (s := s') rfl
  -- exceptions inside the region first meet the clean-up
  have conv : ∀ {A : Type} {r : Option (Except (Val X) A × S)} {c : Cfg Cd X S}
      {ok : A → S → Cfg Cd X S} {er : Val X → S → Cfg Cd X S},
      Sim (cstep O C) n r c ok er →
      (∀ e s, Star (cstep O C) (er e s) (thr C h stk cur e L s)) →
      Sim (cstep O C) n r c ok (fun e s => thr C h stk cur e L s) := by
    intro A r c ok er h1 h2
    match r, h1 with
    | none, h1 => exact h1
    | some (.ok a, s), h1 => exact h1
    | some (.error e, s), h1 => exact Star.trans h1 (h2 e s)
  refine Sim.bind (abs O C) (conv hnew fun e s => hrep i0 e _ s hout) (fun _ _ => rfl)
    fun acc s'' _ => ?_
  refine Sim.step (abs O C) s_swap ?_
  have hsveq : ∀ st : List (Item X), (ys.reverse.map (fun x => itemOf (L x)) ++ [itemOf (L z)]) ++ st =
      ys.reverse.map (fun x => itemOf (L x)) ++ itemOf (L z) :: st := by simp
  have hl := h2 i0 acc s'' hc (ys.reverse.map (fun x => itemOf (L x)) ++ [itemOf (L z)]) _ s3
    (by simp [hxs]) (by rw [← hhc]; exact Nat.le_refl _)
  rw [hsveq] at hl
  have hfr := h3 i0 acc (clearAll (dedup xs) L) s''
  refine Sim.bind (A := Unit)
    (ok := fun _ s => okc acc s) (er := fun e s => thr C h stk cur e L s) (abs O C) ?_
    (fun _ _ => rfl) (fun _ s _ => ⟨0, rfl⟩)
  unfold ownScope
  rw [clearAll_dedup] at hl hfr ⊢
  match hr : ev2 i0 acc (fun x => if xs.contains x then none else L x) s'' with
  | none => rw [hr] at hl; exact hl
  | some (.error e, L', s3) =>
    rw [hr] at hl
    refine Star.trans hl (hrep acc e L' s3 fun y hy => ?_)
    rw [hfr _ _ _ hr y hy]; simp [hy]
  | some (.ok fl, L', s3) =>
    rw [hr] at hl
    obtain ⟨c', hc1, rfl, rfl⟩ := hl
    refine Star.trans hc1 (h4 (jmp k.length :: clean) acc L' s3 (fun y hy => ?_) rfl s6)
    rw [hfr _ _ _ hr y hy]; simp [hy]

/-! ### Comparisons -/

theorem cmp_ok {o : CmpOp} {a b : Val X} :
    Sim (cstep O C) n (O.cmp o a b cur s)
      (.run (pi h (cmpMic o) :: k) ⟨.val b :: .val a :: stk, L, cur, s⟩)
      (fun v s => .run k ⟨.val v :: stk, L, cur, s⟩) (fun e s => thr C h stk cur e L s) := by
  cases o with
  | is => exact ⟨1, rfl⟩
  | isNot => exact ⟨1, rfl⟩
  | isIn => exact Sim.bind (abs O C) contains_ok (fun _ _ => rfl) fun t s' _ => ⟨0, rfl⟩
  | notIn => exact Sim.bind (abs O C) contains_ok (fun _ _ => rfl) fun t s' _ => ⟨0, rfl⟩
  | _ => exact call_ok rfl

/-- `testCmp` leaves out the truth test only where the comparison gave a truth value. -/
theorem testCmp_ok {A : Type} {o : CmpOp} {a b : Val X} {g : Bool → EM X S A}
    {ok : A → S → Cfg Cd X S}
    (hg : ∀ t s, Sim (cstep O C) n (g t s) (.run k ⟨.val (.lit (.bool t)) :: stk, L, cur, s⟩)
      ok (fun e s => thr C h stk cur e L s)) :
    Sim (cstep O C) n ((do let c ← O.cmp o a b cur; let t ← O.truth c cur; g t) s)
      (.run (pi h (cmpMic o) :: testCmp o h k) ⟨.val b :: .val a :: stk, L, cur, s⟩)
      ok (fun e s => thr C h stk cur e L s) := by
  have triv : ∀ (t : Bool) (s : S), ((do let t ← O.truth (.lit (.bool t)) cur; g t : EM X S A)) s =
      g t s := fun t s => rfl
  have gen : testCmp o h k = pi h .toBool :: k →
      Sim (cstep O C) n ((do let c ← O.cmp o a b cur; let t ← O.truth c cur; g t) s)
        (.run (pi h (cmpMic o) :: testCmp o h k) ⟨.val b :: .val a :: stk, L, cur, s⟩)
        ok (fun e s => thr C h stk cur e L s) := by
    intro ht
    rw [ht]
    refine Sim.bind (abs O C) cmp_ok (fun _ _ => rfl) fun v s' _ => ?_
    exact Sim.bind (abs O C) truth_ok (fun _ _ => rfl) fun t s' _ => hg t s'
  cases o with
  | is => exact Sim.step (abs O C) s_isOp (hg _ s)
  | isNot => exact Sim.step (abs O C) s_isOp (hg _ s)
  | isIn =>
    refine Sim.bind (abs O C) cmp_ok (fun _ _ => rfl) fun v s' hv => ?_
    simp only [Ops.cmp, bind, prim] at hv
    split at hv
    · cases hv
    · cases hv
    · cases hv; exact hg _ _
  | notIn =>
    refine Sim.bind (abs O C) cmp_ok (fun _ _ => rfl) fun v s' hv => ?_
    simp only [Ops.cmp, bind, prim] at hv
    split at hv
    · cases hv
    · cases hv
    · cases hv; exact hg _ _
  | _ => exact gen rfl

theorem EM.bind_pure {A : Type} (m : EM X S A) : (m >>= fun a => pure a) = m := by
  funext s
  match hr : m s with
  | none => simp only [Bind.bind, hr]
  | some (.error e, s') => simp only [Bind.bind, hr]
  | some (.ok a, s') => simp only [Bind.bind, hr, pure]

theorem lastCmp_ok {o : CmpOp} {r : Expr} {a b : Val X} {c : Bool} {l : Nat} :
    Sim (cstep O C) n ((do let v ← O.cmp o a b cur; O.truth v cur) s)
      (.run (lastCmp o r c l h k) ⟨.val b :: .val a :: stk, L, cur, s⟩)
      (fun t s => .run (if t = c then lab C l else k) ⟨stk, L, cur, s⟩)
      (fun e s => thr C h stk cur e L s) := by
  have gen := testCmp_ok (O := O) (C := C) (n := n) (o := o) (a := a) (b := b) (h := h)
    (k := ji h (.pjump c) l :: k) (stk := stk) (L := L) (cur := cur) (s := s)
    (g := fun t => (pure t : EM X S Bool))
    (ok := fun t s => .run (if t = c then lab C l else k) ⟨stk, L, cur, s⟩)
    (fun t s => ⟨1, s_pjump⟩)
  have e : (fun v => O.truth v cur >>= fun t => (pure t : EM X S Bool)) =
      fun v => O.truth v cur := funext fun v => EM.bind_pure _
  rw [e] at gen
  unfold lastCmp
  split
  · refine ⟨2, ?_⟩
    simp only [steps, s_isOp, s_pjump]
    cases O.is_ a b <;> cases c <;> rfl
  · exact gen

/-! ### Keyword names and dictionary displays -/

theorem constVal_names : ∀ xs : List Name,
    (constVal (namesConst xs) : Val X) = .tup (strs xs) := by
  have h : ∀ xs : List Name, (constVals (xs.foldr (fun x cs => .cons (.str x) cs) .nil) :
      List (Val X)) = strs xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, constVals, constVal, ih]; rfl
  intro xs
  simp only [namesConst, constVal, h]

theorem constVals_ofList : ∀ ks : List Const,
    (constVals (.ofList ks) : List (Val X)) = ks.map constVal
  | [] => rfl
  | k :: ks => by simp [Consts.ofList, constVals, constVals_ofList ks]

theorem interleave_append : ∀ (ks vs : List (Val X)) (a b : Val X), ks.length = vs.length →
    interleave (ks ++ [a]) (vs ++ [b]) = interleave ks vs ++ [a, b]
  | [], [], _, _, _ => rfl
  | k :: ks, v :: vs, a, b, h => by
    simp only [List.cons_append, interleave, interleave_append ks vs a b (Nat.succ.inj h)]
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

/-- Every second element: the values of a display. -/
def odds : List (Val X) → List (Val X)
  | _ :: v :: r => v :: odds r
  | _ => []

end PyBC
