import BCRun.Near

set_option autoImplicit false

/-!
Two facts about the model of a run.

- `sticky`, `prims_frozen`: when the process has stopped (`idle`, `dead`, `wrong`), no call and no primitive changes
  its state. So `wrong` is never cleared by the program: a command that ends without `wrong` has been inside the
  meaning of the model all the time.
- `callF_call`: the executable run `callF`, with its limit on instructions, gives the value of `call` if it does
  not end in `wrong`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

theorem gate_state {A : Type} (k : St → Except V A × St) {s : St} (h : s.mode ≠ .live) : (gate k s).2 = s := by
  rw [gate_stopped k s h]

theorem not_live {s : St} (h : s.mode ≠ .live) : s.mode.isLive = false := by
  unfold Mode.isLive; split
  · rename_i q; exact absurd q h
  · rfl

/-- **No primitive changes a process that has stopped.** -/
theorem prims_frozen (C : Crypto) (run : Runner) (f : Fn) (y : Yield) {s : St} (h : s.mode ≠ .live) :
    Frozen (prims C run f y) s where
  op _ _ _ := gate_state _ h
  test _ _ _ := gate_state _ h
  next _ _ := gate_state _ h
  method _ _ _ := gate_state _ h
  enter _ _ := gate_state _ h
  unpack _ _ _ _ := gate_state _ h
  newCell v := by unfold prims; dsimp only; rw [not_live h]; rfl
  cellSet c v := by unfold prims; dsimp only; rw [not_live h]; split <;> rfl

theorem lostRun_state (w : Wrong) {s : St} (h : s.mode ≠ .live) : (lostRun w s).2 = s := by
  unfold lostRun; split
  · rename_i q; exact absurd q h
  · rfl

theorem give_state (o : Outcome Obj) (s : St) : (give o s).2 = s := by cases o <;> rfl

theorem start_all (P : St → Prop) (c : Code) (args cells : List V) (s : St) (h : P s) : (c.start args cells s).All P := h

theorem steps_frozen {O : Ops Obj St} {s : St} (h : Frozen O s) (c : Code) (n : Nat) (r : Cfg Nat Obj St)
    (hr : r.All (· = s)) : (steps (c.step O) n r).All (· = s) := by
  induction n generalizing r with
  | zero => exact hr
  | succ n ih => exact ih _ (h.step c r hr)

/-- **No call changes a process that has stopped.** In particular `wrong` is never cleared. -/
theorem sticky (C : Crypto) (d : Nat) (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V) {s : St}
    (h : s.mode ≠ .live) : (call C d f i y args cells s).2 = s := by
  cases d with
  | zero => exact lostRun_state _ h
  | succ d =>
    unfold call
    split
    · exact lostRun_state _ h
    · rename_i c _
      split
      · rename_i ex
        rw [give_state]
        obtain ⟨n, hn⟩ := ex.choose_spec
        have := steps_frozen (prims_frozen C (call C d) f y h) c n _ (start_all (· = s) c args cells s rfl)
        unfold Code.run at hn
        rw [hn] at this
        exact this
      · exact lostRun_state _ h

theorem sticky_wrong (C : Crypto) (d : Nat) (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V) {s : St}
    {w : Wrong} (h : s.wrong = some w) : (call C d f i y args cells s).2.wrong = some w := by
  rw [sticky C d f i y args cells (fun x => by unfold St.wrong at h; rw [x] at h; exact nomatch h)]
  exact h

/-! ### `callF` and `call` -/

/-- The run has left the meaning of the model. -/
def Bad (s : St) : Prop := ∃ w, s.mode = .wrong w

theorem Bad.stopped {s : St} (h : Bad s) : s.mode ≠ .live := by obtain ⟨w, h⟩ := h; rw [h]; exact fun x => nomatch x
theorem odd_bad {A : Type} (x : String) (s : St) (n : Name) : Bad (odd x s n : Except V A × St).2 := ⟨_, rfl⟩

/-- Two runs of calls: in a live process equal results, or the first one is bad. -/
def Alike (run1 run2 : Runner) : Prop := ∀ f i y args cells s, s.mode = .live →
  run1 f i y args cells s = run2 f i y args cells s ∨ Bad (run1 f i y args cells s).2

/-- Equal, or bad: the relation of the results of everything that calls. -/
def Or' {A : Type} (x y : Except V A × St) : Prop := x = y ∨ Bad x.2

theorem attrV_bad (a : Name) (v : V) {s : St} (h : Bad s) : Bad (attrV a v s).2 := by
  unfold attrV
  repeat' split
  all_goals first | exact h | exact odd_bad _ _ _

section
variable {C : Crypto} {run1 run2 : Runner} (g : Alike run1 run2)
include g

theorem Alike.gated (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V) (s : St) :
    Or' (gate (run1 f i y args cells) s) (gate (run2 f i y args cells) s) := by
  unfold gate; split
  · rename_i h; exact g f i y args cells s h
  · exact .inl rfl

theorem Alike.callRaw (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) (h : s.mode = .live) :
    Or' (callRaw run1 f args kw s) (callRaw run2 f args kw s) := by
  unfold BCRun.callRaw
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact g _ _ _ _ _ _ h

theorem Alike.callFn (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) (h : s.mode = .live) :
    Or' (callFn run1 f args kw s) (callFn run2 f args kw s) := by
  unfold BCRun.callFn
  split
  · unfold callGuarded
    split
    · exact .inl rfl
    · exact g _ _ _ _ _ _ h
  · exact .inl rfl
  · exact g.callRaw f args kw s h

theorem Alike.collect (v : V) (s : St) (h : s.mode = .live) : Or' (collect run1 v s) (collect run2 v s) := by
  unfold BCRun.collect
  split
  · rename_i f i cells it
    dsimp only
    rcases g f (some i) (fun v s => (.ok noneV, s.setOut (v :: s.out))) [it] cells (s.setOut []) h with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize run1 f (some i) _ [it] cells _ = o at b ⊢
      rcases o with ⟨_ | _, _⟩ <;> exact b
  · exact .inl rfl

theorem Alike.search (stop : Bool) (v : V) (s : St) (h : s.mode = .live) : Or' (search run1 stop v s) (search run2 stop v s) := by
  unfold BCRun.search
  split
  · rename_i f i cells it
    dsimp only
    generalize hy : (fun (v : V) (s : St) => (match truthV s v with
      | some b => if b = stop then (.error haltV, s.setMode .idle) else (.ok noneV, s)
      | none => odd "truth" s : Res St)) = y
    rcases g f (some i) y [it] cells s h with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize run1 f (some i) y [it] cells s = o at b ⊢
      obtain ⟨r, t⟩ := o
      obtain ⟨w, hw⟩ := b
      dsimp only at hw ⊢
      rw [hw]
      dsimp only
      cases r <;> exact ⟨w, hw⟩
  · exact .inl rfl

theorem Alike.enterManager (f : Fn) (args : List V) (s : St) (h : s.mode = .live) :
    Or' (enterManager run1 f args s) (enterManager run2 f args s) := by
  unfold BCRun.enterManager
  dsimp only
  rcases g f none (fun v s => (.error haltV, (s.setOut [v]).setMode .idle)) args [] s h with e | b
  · rw [e]; exact .inl rfl
  · right
    generalize run1 f none _ args [] s = o at b ⊢
    obtain ⟨r, t⟩ := o
    obtain ⟨w, hw⟩ := b
    dsimp only at hw ⊢
    rw [hw]
    dsimp only
    cases r <;> exact ⟨w, hw⟩

theorem Alike.exitManager (f : Fn) (args : List V) (k j : Nat) (how : Option V) (s : St) :
    Or' (exitManager run1 f args k j how s) (exitManager run2 f args k j how s) := by
  unfold BCRun.exitManager
  split
  · exact .inl rfl
  · dsimp only
    rename_i s0 _
    generalize (fun (_ : V) (t : St) => (if t.saves.length = j then _ else _ : Res St)) = y
    rcases g.gated f none y args [] s0 with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize gate (run1 f none y args []) s0 = o at b ⊢
      rcases o with ⟨_ | _, _⟩ <;> exact b

theorem Alike.enterV (v : V) (s : St) (h : s.mode = .live) : Or' (enterV run1 v s) (enterV run2 v s) := by
  unfold BCRun.enterV
  split
  · exact g.enterManager _ _ _ h
  all_goals exact .inl rfl

theorem Alike.exitV (x : Obj) (how : Option V) (s : St) : Or' (exitV C run1 x how s) (exitV C run2 x how s) := by
  unfold BCRun.exitV
  dsimp only
  split
  · exact g.exitManager _ _ _ _ _ _
  all_goals exact .inl rfl

/-- What `construct` does with the values of an iterable. -/
theorem Alike.convert (args : List V) (k : List V → St → Res St) (hk : ∀ vs s, Bad s → Bad (k vs s).2) (s : St) (h : s.mode = .live) :
    Or' (match args with
      | [] => k [] s
      | [v] => match BCRun.collect run1 v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)
      | _ => throwC .TypeError s)
      (match args with
      | [] => k [] s
      | [v] => match BCRun.collect run2 v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)
      | _ => throwC .TypeError s) := by
  split
  · exact .inl rfl
  · rename_i v
    rcases g.collect v s h with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize BCRun.collect run1 v s = o at b ⊢
      rcases o with ⟨_ | vs, t⟩
      · exact b
      · exact hk vs t b
  · exact .inl rfl

theorem Alike.construct (c : Cls) (args : List V) (kw : List (Name × V)) (s : St) (h : s.mode = .live) :
    Or' (construct run1 c args kw s) (construct run2 c args kw s) := by
  have obj : ∀ f, Or'
      (match BCRun.callFn run1 f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c [])) with
        | (.ok _, s') => (.ok (.obj (.ref s.next)), s') | r => r)
      (match BCRun.callFn run2 f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c [])) with
        | (.ok _, s') => (.ok (.obj (.ref s.next)), s') | r => r) := by
    intro f
    rcases g.callFn f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c [])) h with e | b
    · rw [e]; exact .inl rfl
    · right
      generalize BCRun.callFn run1 f _ kw _ = o at b ⊢
      rcases o with ⟨_ | _, t⟩ <;> exact b
  unfold BCRun.construct
  dsimp only
  split
  · exact obj _
  · exact obj _
  · exact obj _
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact g.convert _ (fun vs s => (.ok (.tup vs), s)) (fun _ _ h => h) s h
        · exact g.convert _ (fun vs s => new (.list vs) s) (fun _ _ h => h) s h
        · refine g.convert _ (fun vs s => match distinct [] vs with
            | some vs => new (.set vs) s
            | none => odd "set" s) (fun vs s h => ?_) s h
          split
          · exact h
          · exact odd_bad _ _ _
        · refine g.convert _ (fun vs s => match (rowsOf vs).bind fun rs => (pairUp rs.flatten).bind (dictMake []) with
            | some kvs => new (.dict kvs) s
            | none => odd "dict" s) (fun vs s h => ?_) s h
          split
          · exact h
          · exact odd_bad _ _ _
        all_goals exact .inl rfl

/-- What a method of the standard library does with the values of an iterable. -/
theorem Alike.consume (v : V) (k : List V → St → Res St) (hk : ∀ vs s, Bad s → Bad (k vs s).2) (s : St) (h : s.mode = .live) :
    Or' (match BCRun.collect run1 v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s))
      (match BCRun.collect run2 v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)) := by
  rcases g.collect v s h with e | b
  · rw [e]; exact .inl rfl
  · right
    generalize BCRun.collect run1 v s = o at b ⊢
    rcases o with ⟨_ | vs, t⟩
    · exact b
    · exact hk vs t b

theorem Alike.callV (f : V) (args : List V) (kw : List (Name × V)) (s : St) (h : s.mode = .live) :
    Or' (callV C run1 f args kw s) (callV C run2 f args kw s) := by
  unfold BCRun.callV
  split
  · exact g.callFn _ _ _ _ h
  · exact g.callRaw _ _ _ _ h
  · exact g.callFn _ _ _ _ h
  · exact g.construct _ _ _ _ h
  · split
    · dsimp only
      split
      · split
        · exact g _ _ _ _ _ _ h
        · exact .inl rfl
      · split
        · exact g _ _ _ _ _ _ h
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  · split
    · exact g.search _ _ _ h
    · exact .inl rfl
  · split
    · exact g.search _ _ _ h
    · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · split
    · refine g.consume _ (fun vs s => match joinV true _ vs with
        | some x => (.ok x, s) | none => odd "join" s) (fun vs s h => ?_) s h
      split
      · exact h
      · exact odd_bad _ _ _
    · refine g.consume _ (fun vs s => match joinV false _ vs with
        | some x => (.ok x, s) | none => odd "join" s) (fun vs s h => ?_) s h
      split
      · exact h
      · exact odd_bad _ _ _
    · rename_i i v
      refine g.consume _ (fun vs s => match s.cell i with
        | some (.list xs) => (.ok noneV, s.setCell i (.list (xs ++ vs)))
        | _ => odd "extend" s) (fun vs s h => ?_) s h
      split
      · exact h
      · exact odd_bad _ _ _
    · rename_i i x v
      refine g.consume _ (fun vs s => match rowsOf vs with
        | some rs => gate (onConn i x (fun p => runMany p x rs)) s
        | none => odd "executemany" s x) (fun vs s h => ?_) s h
      split
      · rw [gate_state _ h.stopped]; exact h
      · exact odd_bad _ _ _
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
  · split
    · exact g.exitV _ _ _
    · exact .inl rfl
  · exact .inl rfl

omit g in
theorem drain_mode (v : V) {s : St} {vs : List V} {t : St} (e : drain s v = some (vs, t)) : t.mode = s.mode := by
  revert e
  unfold drain
  repeat' split
  all_goals first
    | (intro e; injection e with e; injection e with _ e; subst e; rfl)
    | (intro e
       obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.mp e
       injection e with _ e; subst e; rfl)

theorem Alike.opM (f : Fn) (y : Yield) (o : Op) (vs : List V) (s : St) (h : s.mode = .live) :
    Or' (opM C run1 f y o vs s) (opM C run2 f y o vs s) := by
  have hl : ∀ (v : V) (k1 k2 : Nat → List V → Res St), (∀ i vs, Or' (k1 i vs) (k2 i vs)) →
      Or' (onList v k1 s) (onList v k2 s) := by
    intro v k1 k2 h
    unfold onList
    repeat' split
    all_goals first | exact h _ _ | exact .inl rfl
  unfold BCRun.opM
  split
  case h_11 => 
    refine hl _ _ _ fun i xs => g.consume _ (fun ys s => (.ok noneV, s.setCell i (.list (xs ++ ys)))) (fun _ _ h => h) s h
  all_goals first
    | exact .inl rfl
    | exact g.exitV _ _ _
    | (split
       · split
         · exact .inl rfl
         · exact g.callV _ _ _ _ h
       · exact g.callV _ _ _ _ h)
    | (split
       · exact g.callV _ _ _ _ h
       · exact .inl rfl)
    | (split
       · exact g.callV _ _ _ _ ((drain_mode _ ‹_›).trans h)
       · exact .inl rfl)

theorem Alike.near (f : Fn) (y : Yield) :
    Near (prims C run1 f y) (prims C run2 f y).op (prims C run2 f y).enter Bad where
  op o vs cur s := by
    show Or' (gate (BCRun.opM C run1 f y o vs) s) (gate (BCRun.opM C run2 f y o vs) s)
    unfold gate; split
    · exact g.opM f y o vs s ‹_›
    · exact .inl rfl
  enter v cur s := by
    show Or' (gate (BCRun.enterV run1 v) s) (gate (BCRun.enterV run2 v) s)
    unfold gate; split
    · exact g.enterV v s ‹_›
    · exact .inl rfl
  stays s h := prims_frozen C run1 f y h.stopped
end

theorem lostRun_bad (w : Wrong) (s : St) (h : s.mode = .live) : Bad (lostRun w s).2 := by
  unfold lostRun; rw [h]; exact ⟨w, rfl⟩

theorem callF_stopped (C : Crypto) (fuel d : Nat) (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V)
    {s : St} (h : s.mode ≠ .live) : (callF C fuel d f i y args cells s).2 = s := by
  cases d with
  | zero => exact lostRun_state _ h
  | succ d =>
    unfold callF
    split
    · exact lostRun_state _ h
    · rename_i c _
      have := steps_frozen (prims_frozen C (callF C fuel d) f y h) c fuel _ (start_all (· = s) c args cells s rfl)
      rw [runTo_steps]
      generalize steps _ _ _ = r at this ⊢
      cases r with
      | done o t => dsimp only; rw [give_state]; exact this
      | run | stuck => exact lostRun_state _ h

/-- `callF` and `call` agree at every depth. -/
theorem callF_alike (C : Crypto) (fuel d : Nat) : Alike (callF C fuel d) (call C d) := by
  induction d with
  | zero => exact fun f i y args cells s _ => .inl rfl
  | succ d ih =>
    intro f i y args cells s h
    unfold callF
    rcases hc : codeOf f i with _ | c
    · left; unfold call; rw [hc]
    · dsimp only
      rw [runTo_steps]
      have near := ih.near (C := C) f y
      have hs : ∀ (n : Nat) (r : Cfg Nat Obj St), steps (c.step (prims C (callF C fuel d) f y)) n r =
          steps (c.step (prims C (call C d) f y)) n r ∨
          (steps (c.step (prims C (callF C fuel d) f y)) n r).All Bad := by
        have : ∀ (n : Nat) (r r2 : Cfg Nat Obj St), r = r2 ∨ r.All Bad →
            steps (c.step (prims C (callF C fuel d) f y)) n r = steps (c.step (prims C (call C d) f y)) n r2 ∨
            (steps (c.step (prims C (callF C fuel d) f y)) n r).All Bad := by
          intro n
          induction n with
          | zero => exact fun _ _ h => h
          | succ n ihn => exact fun r r2 h => ihn _ _ (near.step c h)
        exact fun n r => this n r r (.inl rfl)
      have hn := hs fuel (c.start args cells s)
      generalize hr : steps (c.step (prims C (callF C fuel d) f y)) fuel (c.start args cells s) = r at hn ⊢
      cases r with
      | done o t =>
        rcases hn with e | b
        · exact .inl (call_done C d f i y args cells s c hc (n := fuel) e.symm).symm
        · right; dsimp only; rw [give_state]; exact b
      | run | stuck => exact .inr (lostRun_bad _ _ h)

/-- **A finished `callF` gives the value of `call`.** -/
theorem callF_call (C : Crypto) (fuel d : Nat) (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V) (s : St)
    (h : s.mode = .live) (hw : (callF C fuel d f i y args cells s).2.wrong = none) :
    call C d f i y args cells s = callF C fuel d f i y args cells s := by
  rcases callF_alike C fuel d f i y args cells s h with e | ⟨w, b⟩
  · exact e.symm
  · unfold St.wrong at hw; rw [b] at hw; exact nomatch hw

end BCRun
