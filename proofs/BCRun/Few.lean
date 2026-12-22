import BCRun.Keep

set_option autoImplicit false

/-!
Everything that calls code objects does so finitely often: for a given run of calls `R` and given arguments there is a finite list of
calls, and a run that answers these like `R` leads to the same result. This holds for the primitives, for one instruction
and for any number of instructions. It is the first half of the argument in `BCRun.Fuel`.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

/-- One call of a code object. -/
structure Ask where
  f : Fn
  i : Option Nat
  y : Yield
  args : List V
  cells : List V
  s : St

def Ask.of (q : Ask) (run : Runner) : Res St := run q.f q.i q.y q.args q.cells q.s

/-- The two runs give the same answers to the calls of `L`. -/
def On (L : List Ask) (r R : Runner) : Prop := ∀ q ∈ L, q.of r = q.of R

theorem On.left {L M : List Ask} {r R : Runner} (h : On (L ++ M) r R) : On L r R := fun q m => h q (List.mem_append_left _ m)
theorem On.right {L M : List Ask} {r R : Runner} (h : On (L ++ M) r R) : On M r R := fun q m => h q (List.mem_append_right _ m)
theorem On.one {f : Fn} {i : Option Nat} {y : Yield} {args cells : List V} {s : St} {r R : Runner} (h : On [⟨f, i, y, args, cells, s⟩] r R) :
    r f i y args cells s = R f i y args cells s := h _ (List.mem_singleton.mpr rfl)

section
variable (C : Crypto) (R : Runner)

theorem gated_few (f : Fn) (i : Option Nat) (y : Yield) (args cells : List V) (s : St) :
    ∃ L, ∀ r, On L r R → gate (r f i y args cells) s = gate (R f i y args cells) s :=
  ⟨[⟨f, i, y, args, cells, s⟩], fun r h => by unfold gate; rw [h.one]⟩

theorem callRaw_few (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) :
    ∃ L, ∀ r, On L r R → callRaw r f args kw s = callRaw R f args kw s := by
  unfold BCRun.callRaw
  split
  · exact ⟨[], fun _ _ => rfl⟩
  · split
    · exact ⟨[], fun _ _ => rfl⟩
    · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => h.one⟩

theorem callFn_few (f : Fn) (args : List V) (kw : List (Name × V)) (s : St) :
    ∃ L, ∀ r, On L r R → callFn r f args kw s = callFn R f args kw s := by
  unfold BCRun.callFn
  split
  · unfold callGuarded
    split
    · exact ⟨[], fun _ _ => rfl⟩
    · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => h.one⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · exact callRaw_few R f args kw s

theorem collect_few (v : V) (s : St) : ∃ L, ∀ r, On L r R → collect r v s = collect R v s := by
  unfold BCRun.collect
  split
  · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => by dsimp only; rw [h.one]⟩
  · exact ⟨[], fun _ _ => rfl⟩

theorem search_few (stop : Bool) (v : V) (s : St) : ∃ L, ∀ r, On L r R → search r stop v s = search R stop v s := by
  unfold BCRun.search
  split
  · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => by dsimp only; rw [h.one]⟩
  · exact ⟨[], fun _ _ => rfl⟩

theorem enterManager_few (f : Fn) (args : List V) (s : St) :
    ∃ L, ∀ r, On L r R → enterManager r f args s = enterManager R f args s := by
  unfold BCRun.enterManager
  exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => by dsimp only; rw [h.one]⟩

theorem exitManager_few (f : Fn) (args : List V) (k j : Nat) (how : Option V) (s : St) :
    ∃ L, ∀ r, On L r R → exitManager r f args k j how s = exitManager R f args k j how s := by
  unfold BCRun.exitManager
  split
  · exact ⟨[], fun _ _ => rfl⟩
  · dsimp only
    rename_i s0 _
    generalize (fun (_ : V) (t : St) => (if t.saves.length = j then _ else _ : Res St)) = y
    obtain ⟨L, k⟩ := gated_few R f none y args [] s0
    exact ⟨L, fun r h => by rw [k r h]⟩

theorem enterV_few (v : V) (s : St) : ∃ L, ∀ r, On L r R → enterV r v s = enterV R v s := by
  unfold BCRun.enterV
  split
  · exact enterManager_few R _ _ _
  all_goals exact ⟨[], fun _ _ => rfl⟩

theorem exitV_few (x : Obj) (how : Option V) (s : St) : ∃ L, ∀ r, On L r R → exitV C r x how s = exitV C R x how s := by
  unfold BCRun.exitV
  dsimp only
  split
  · exact exitManager_few R _ _ _ _ _ _
  all_goals exact ⟨[], fun _ _ => rfl⟩

theorem consume_few (v : V) (k : List V → St → Res St) (s : St) :
    ∃ L, ∀ r, On L r R → (match BCRun.collect r v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s) : Res St) =
      (match BCRun.collect R v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)) := by
  obtain ⟨L, h⟩ := collect_few R v s
  exact ⟨L, fun r a => by rw [h r a]⟩

theorem convert_few (args : List V) (k : List V → St → Res St) (s : St) :
    ∃ L, ∀ r, On L r R → (match args with
      | [] => k [] s
      | [v] => match BCRun.collect r v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)
      | _ => throwC .TypeError s : Res St) =
      (match args with
      | [] => k [] s
      | [v] => match BCRun.collect R v s with | (.ok vs, s) => k vs s | (.error e, s) => (.error e, s)
      | _ => throwC .TypeError s) := by
  split
  · exact ⟨[], fun _ _ => rfl⟩
  · exact consume_few R _ k s
  · exact ⟨[], fun _ _ => rfl⟩

theorem construct_few (c : Cls) (args : List V) (kw : List (Name × V)) (s : St) :
    ∃ L, ∀ r, On L r R → construct r c args kw s = construct R c args kw s := by
  have obj : ∀ f, ∃ L, ∀ r, On L r R →
      (match BCRun.callFn r f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c [])) with
        | (.ok _, s') => (.ok (.obj (.ref s.next)), s') | r => r : Res St) =
      (match BCRun.callFn R f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c [])) with
        | (.ok _, s') => (.ok (.obj (.ref s.next)), s') | r => r) := by
    intro f
    obtain ⟨L, h⟩ := callFn_few R f (.obj (.ref s.next) :: args) kw (s.alloc (.inst c []))
    exact ⟨L, fun r a => by rw [h r a]⟩
  unfold BCRun.construct
  dsimp only
  split
  · exact obj _
  · exact obj _
  · exact obj _
  · split
    · exact ⟨[], fun _ _ => rfl⟩
    · split
      · exact ⟨[], fun _ _ => rfl⟩
      · split
        · exact convert_few R _ (fun vs s => (.ok (.tup vs), s)) s
        · exact convert_few R _ (fun vs s => new (.list vs) s) s
        · exact convert_few R _ (fun vs s => match distinct [] vs with
            | some vs => new (.set vs) s
            | none => odd "set" s) s
        · exact convert_few R _ (fun vs s => match (rowsOf vs).bind fun rs => (pairUp rs.flatten).bind (dictMake []) with
            | some kvs => new (.dict kvs) s
            | none => odd "dict" s) s
        all_goals exact ⟨[], fun _ _ => rfl⟩

theorem callV_few (f : V) (args : List V) (kw : List (Name × V)) (s : St) :
    ∃ L, ∀ r, On L r R → callV C r f args kw s = callV C R f args kw s := by
  unfold BCRun.callV
  split
  · exact callFn_few R _ _ _ _
  · exact callRaw_few R _ _ _ _
  · exact callFn_few R _ _ _ _
  · exact construct_few R _ _ _ _
  · split
    · dsimp only
      split
      · split
        · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => h.one⟩
        · exact ⟨[], fun _ _ => rfl⟩
      · split
        · exact ⟨[⟨_, _, _, _, _, _⟩], fun r h => h.one⟩
        · exact ⟨[], fun _ _ => rfl⟩
      · exact ⟨[], fun _ _ => rfl⟩
    · exact ⟨[], fun _ _ => rfl⟩
  · split
    · exact search_few R _ _ _
    · exact ⟨[], fun _ _ => rfl⟩
  · split
    · exact search_few R _ _ _
    · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩
  · split
    · exact consume_few R _ (fun vs s => match joinV true _ vs with
        | some x => (.ok x, s) | none => odd "join" s) s
    · exact consume_few R _ (fun vs s => match joinV false _ vs with
        | some x => (.ok x, s) | none => odd "join" s) s
    · rename_i i v
      exact consume_few R _ (fun vs s => match s.cell i with
        | some (.list xs) => (.ok noneV, s.setCell i (.list (xs ++ vs)))
        | _ => odd "extend" s) s
    · rename_i i x v
      exact consume_few R _ (fun vs s => match rowsOf vs with
        | some rs => gate (onConn i x (fun p => runMany p x rs)) s
        | none => odd "executemany" s x) s
    · exact ⟨[], fun _ _ => rfl⟩
    · exact ⟨[], fun _ _ => rfl⟩
    · exact ⟨[], fun _ _ => rfl⟩
  · split
    · exact exitV_few C R _ _ _
    · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩

theorem onList_few (v : V) (k : Runner → Nat → List V → Res St) (s : St)
    (h : ∀ i vs, ∃ L, ∀ r, On L r R → k r i vs = k R i vs) : ∃ L, ∀ r, On L r R → onList v (k r) s = onList v (k R) s := by
  unfold onList
  split
  · split
    · exact h _ _
    · exact ⟨[], fun _ _ => rfl⟩
  · exact ⟨[], fun _ _ => rfl⟩

theorem opM_few (f : Fn) (y : Yield) (o : Op) (vs : List V) (s : St) :
    ∃ L, ∀ r, On L r R → opM C r f y o vs s = opM C R f y o vs s := by
  unfold BCRun.opM
  split
  case h_11 =>
    exact onList_few R _ (fun r i xs => match BCRun.collect r _ s with
      | (.ok ys, s) => (.ok noneV, s.setCell i (.list (xs ++ ys))) | (.error e, s) => (.error e, s)) s fun i xs =>
        consume_few R _ (fun ys s => (.ok noneV, s.setCell i (.list (xs ++ ys)))) s
  all_goals first
    | exact ⟨[], fun _ _ => rfl⟩
    | exact exitV_few C R _ _ _
    | (split
       · split
         · exact ⟨[], fun _ _ => rfl⟩
         · exact callV_few C R _ _ _ _
       · exact callV_few C R _ _ _ _)
    | (split
       · exact callV_few C R _ _ _ _
       · exact ⟨[], fun _ _ => rfl⟩)

/-! ### The machine -/
theorem op_few (f : Fn) (y : Yield) (o : Op) (vs : List V) (cur : Option V) (s : St) :
    ∃ L, ∀ r, On L r R → (prims C r f y).op o vs cur s = (prims C R f y).op o vs cur s := by
  obtain ⟨L, k⟩ := opM_few C R f y o vs s
  exact ⟨L, fun r a => by show gate _ _ = gate _ _; unfold gate; rw [k r a]⟩
theorem enter_few (f : Fn) (y : Yield) (v : V) (cur : Option V) (s : St) :
    ∃ L, ∀ r, On L r R → (prims C r f y).enter v cur s = (prims C R f y).enter v cur s := by
  obtain ⟨L, k⟩ := enterV_few R v s
  exact ⟨L, fun r a => by show gate _ _ = gate _ _; unfold gate; rw [k r a]⟩
end

/-- Primitives of which two depend on the run of calls. -/
abbrev Mix (O : Ops Obj St) (op' : Runner → Op → List V → Option V → St → Except V V × St)
    (en' : Runner → V → Option V → St → Except V (V × V) × St) (r : Runner) : Ops Obj St := {O with op := op' r, enter := en' r}

section
variable {R : Runner} {O : Ops Obj St} {op' : Runner → Op → List V → Option V → St → Except V V × St}
  {en' : Runner → V → Option V → St → Except V (V × V) × St}
  (hop : ∀ o vs cur s, ∃ L, ∀ r, On L r R → op' r o vs cur s = op' R o vs cur s)
  (hen : ∀ v cur s, ∃ L, ∀ r, On L r R → en' r v cur s = en' R v cur s)
include hop

theorem opc_few (o : Op) (vs : List V) (cur : Option V) (s : St) :
    ∃ L, ∀ r, On L r R → (Mix O op' en' r).opc o vs cur s = (Mix O op' en' R).opc o vs cur s := by
  unfold Ops.opc
  repeat' split
  all_goals first
    | exact ⟨[], fun _ _ => rfl⟩
    | exact hop _ _ _ _
theorem push_few (r' : List (Item Obj)) (o : Op) (vs : List V) (cur : Option V) (s : St) :
    ∃ L, ∀ r, On L r R → push r' cur ((Mix O op' en' r).opc o vs cur s) = push r' cur ((Mix O op' en' R).opc o vs cur s) := by
  obtain ⟨L, k⟩ := opc_few hop o vs cur s
  exact ⟨L, fun r a => by rw [k r a]⟩
theorem callEx_few (kw : Bool) (p : PData Obj St) :
    ∃ L, ∀ r, On L r R → pexec (Mix O op' en' r) (.callEx kw) p = pexec (Mix O op' en' R) (.callEx kw) p := by
  obtain ⟨stk, cur, s⟩ := p
  cases kw
  · rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩
    case cons.val.cons.null.cons.val => exact push_few hop _ _ _ _ _
    all_goals exact ⟨[], fun _ _ => rfl⟩
  · rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩⟩
    case cons.val.cons.val.cons.null.cons.val => exact push_few hop _ _ _ _ _
    all_goals exact ⟨[], fun _ _ => rfl⟩
theorem raise_few (n : Nat) (p : PData Obj St) :
    ∃ L, ∀ r, On L r R → pexec (Mix O op' en' r) (.raise n) p = pexec (Mix O op' en' R) (.raise n) p := by
  obtain ⟨stk, cur, s⟩ := p
  have hf : ∀ (mk : St → PData Obj St) o vs s, ∃ L, ∀ r, On L r R → fail mk ((Mix O op' en' r).opc o vs cur s) = fail mk ((Mix O op' en' R).opc o vs cur s) := by
    intro mk o vs s
    obtain ⟨L, k⟩ := opc_few hop o vs cur s
    exact ⟨L, fun r a => by rw [k r a]⟩
  have go : ∀ O' : Ops Obj St, (n = 0 → cur = none) → PyBC.pexec O' (.raise n) ⟨stk, cur, s⟩ =
      match takeVals n stk with
      | some (vs, r) => fail (fun s => ⟨r, cur, s⟩) (O'.opc .raise vs cur s)
      | none => .stuck := by
    intro O' hn
    cases n with
    | zero => rw [hn rfl]; simp only [PyBC.pexec]; rcases takeVals 0 stk with _ | ⟨_, _⟩ <;> rfl
    | succ n => simp only [PyBC.pexec]; rcases takeVals (n + 1) stk with _ | ⟨_, _⟩ <;> rfl
  by_cases hn : n = 0 → cur = none
  · simp only [go _ hn]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact ⟨[], fun _ _ => rfl⟩
    · exact hf _ _ _ _
  · cases n with
    | zero => cases cur with
      | none => exact absurd (fun _ => rfl) hn
      | some => rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact ⟨[], fun _ _ => rfl⟩
    | succ => exact absurd (fun x => nomatch x) hn
theorem exitExc_few (p : PData Obj St) :
    ∃ L, ∀ r, On L r R → pexec (Mix O op' en' r) .exitExc p = pexec (Mix O op' en' R) .exitExc p := by
  obtain ⟨stk, cur, s⟩ := p
  rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, st⟩⟩⟩⟩
  case cons.val.cons.saved.cons.lasti.cons.val => exact push_few hop _ _ _ _ _
  all_goals exact ⟨[], fun _ _ => rfl⟩

include hen in
theorem pexec_few (m : PMic) (p : PData Obj St) :
    ∃ L, ∀ r, On L r R → pexec (Mix O op' en' r) m p = pexec (Mix O op' en' R) m p := by
  obtain ⟨stk, cur, s⟩ := p
  have hp : ∀ r' o vs s, ∃ L, ∀ r, On L r R → push r' cur ((Mix O op' en' r).opc o vs cur s) = push r' cur ((Mix O op' en' R).opc o vs cur s) := by
    intro r' o vs s
    obtain ⟨L, k⟩ := opc_few hop o vs cur s
    exact ⟨L, fun r a => by rw [k r a]⟩
  have hd : ∀ r' o vs s, ∃ L, ∀ r, On L r R → PyBC.drop r' cur ((Mix O op' en' r).opc o vs cur s) = PyBC.drop r' cur ((Mix O op' en' R).opc o vs cur s) := by
    intro r' o vs s
    obtain ⟨L, k⟩ := opc_few hop o vs cur s
    exact ⟨L, fun r a => by rw [k r a]⟩
  cases m with
  | op o n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact ⟨[], fun _ _ => rfl⟩
    · exact hp _ _ _ _
  | eff o n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact ⟨[], fun _ _ => rfl⟩
    · exact hd _ _ _ _
  | into o n i =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, r⟩
    · exact ⟨[], fun _ _ => rfl⟩
    · dsimp only
      rcases r[i]? with _ | _ | _ | _ | _ <;> first | exact ⟨[], fun _ _ => rfl⟩ | exact hd _ _ _ _
  | keyMap n =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    rename_i v
    cases v with
    | tup ks =>
      dsimp only [PyBC.pexec]
      rcases takeVals n st with _ | ⟨vs, r⟩
      · exact ⟨[], fun _ _ => rfl⟩
      · dsimp only
        split
        · exact hp _ _ _ _
        · exact ⟨[], fun _ _ => rfl⟩
    | _ => exact ⟨[], fun _ _ => rfl⟩
  | call n =>
    dsimp only [PyBC.pexec]
    rcases takeVals n stk with _ | ⟨vs, _ | ⟨it, _ | ⟨_ | _ | _ | _, r⟩⟩⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    dsimp only
    rcases selfArgs it with _ | w
    · exact ⟨[], fun _ _ => rfl⟩
    · exact hp _ _ _ _
  | callKw n =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    rename_i v
    cases v with
    | tup ks =>
      dsimp only [PyBC.pexec]
      rcases takeVals n st with _ | ⟨vs, _ | ⟨it, _ | ⟨_ | _ | _ | _, r⟩⟩⟩
      any_goals exact ⟨[], fun _ _ => rfl⟩
      dsimp only
      rcases selfArgs it with _ | w
      · exact ⟨[], fun _ _ => rfl⟩
      · exact hp _ _ _ _
    | _ => exact ⟨[], fun _ _ => rfl⟩
  | callEx kw => exact callEx_few hop kw _
  | exitExc => exact exitExc_few hop _
  | enter =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    rename_i v
    dsimp only [PyBC.pexec]
    obtain ⟨L, k⟩ := hen v cur s
    exact ⟨L, fun r a => by
      rw [k r a]⟩
  | raise n => exact raise_few hop n _
  | not | pjump b =>
    rcases stk with _ | ⟨v | _ | _ | _, _⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    cases v with
    | lit c => cases c <;> exact ⟨[], fun _ _ => rfl⟩
    | _ => exact ⟨[], fun _ _ => rfl⟩
  | reraise n => cases n <;> rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact ⟨[], fun _ _ => rfl⟩
  | _ =>
    first
      | exact ⟨[], fun _ _ => rfl⟩
      | rcases stk with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _⟩⟩ <;> exact ⟨[], fun _ _ => rfl⟩

theorem lexec_few (nm : Nat → Name) (m : LMic) (x : Nat) (d : Data Obj St) :
    ∃ L, ∀ r, On L r R → lexec (Mix O op' en' r) nm m x d = lexec (Mix O op' en' R) nm m x d := by
  obtain ⟨stk, E, cur, s⟩ := d
  have hf : ∀ (mk : St → Data Obj St), ∃ L, ∀ r, On L r R → fail mk ((Mix O op' en' r).opc (.unbound (nm x)) [] cur s) =
      fail mk ((Mix O op' en' R).opc (.unbound (nm x)) [] cur s) := by
    intro mk
    obtain ⟨L, k⟩ := opc_few hop (.unbound (nm x)) [] cur s
    exact ⟨L, fun r a => by rw [k r a]⟩
  cases m with
  | fastChk | del =>
    dsimp only [PyBC.lexec]
    rcases E x with _ | v
    · exact hf _
    · exact ⟨[], fun _ _ => rfl⟩
  | deref =>
    dsimp only [PyBC.lexec]
    rcases E x with _ | c
    · exact ⟨[], fun _ _ => rfl⟩
    · dsimp only
      rcases O.cellGet c s with _ | v
      · exact hf _
      · exact ⟨[], fun _ _ => rfl⟩
  | derefChk =>
    dsimp only [PyBC.lexec]
    rcases E x with _ | c
    · exact hf _
    · dsimp only
      rcases O.cellGet c s with _ | v
      · exact hf _
      · exact ⟨[], fun _ _ => rfl⟩
  | setDerefChk =>
    rcases stk with _ | ⟨_ | _ | _ | _, st⟩
    any_goals exact ⟨[], fun _ _ => rfl⟩
    dsimp only [PyBC.lexec]
    rcases E x with _ | c
    · exact hf _
    · exact ⟨[], fun _ _ => rfl⟩
  | _ =>
    first
      | exact ⟨[], fun _ _ => rfl⟩
      | rcases stk with _ | ⟨_ | _ | _ | _, _⟩ <;> exact ⟨[], fun _ _ => rfl⟩

include hen in
theorem exec_few (nm : Nat → Name) (m : Mic) (d : Data Obj St) :
    ∃ L, ∀ r, On L r R → exec (Mix O op' en' r) nm m d = exec (Mix O op' en' R) nm m d := by
  cases m with
  | pur m =>
    obtain ⟨L, k⟩ := pexec_few hop hen m ⟨d.stk, d.cur, d.s⟩
    exact ⟨L, fun r a => by unfold PyBC.exec; dsimp only; rw [k r a]⟩
  | loc a x => exact lexec_few hop nm a x d

include hen in
theorem execs_few (nm : Nat → Name) (ms : List Mic) (d : Data Obj St) :
    ∃ L, ∀ r, On L r R → execs (Mix O op' en' r) nm ms d = execs (Mix O op' en' R) nm ms d := by
  induction ms generalizing d with
  | nil => exact ⟨[], fun _ _ => rfl⟩
  | cons m ms ih =>
    cases ms with
    | nil => exact exec_few hop hen nm m d
    | cons m' ms =>
      obtain ⟨L, k⟩ := exec_few hop hen nm m d
      rcases e : exec (Mix O op' en' R) nm m d with d' | _ | _ | _ | _
      · obtain ⟨M, k'⟩ := ih d'
        refine ⟨L ++ M, fun r a => ?_⟩
        unfold PyBC.execs
        rw [k r a.left, e]
        exact k' r a.right
      all_goals exact ⟨L, fun r a => by unfold PyBC.execs; rw [k r a, e]⟩

include hen in
theorem step_few (c : Code) (z : Cfg Nat Obj St) : ∃ L, ∀ r, On L r R → c.step (Mix O op' en' r) z = c.step (Mix O op' en' R) z := by
  cases z with
  | run pc d =>
    unfold Code.step
    dsimp only
    rcases c.decode pc with _ | i
    · exact ⟨[], fun _ _ => rfl⟩
    · obtain ⟨L, k⟩ := execs_few hop hen c.slotName i.ms d
      exact ⟨L, fun r a => by dsimp only; rw [k r a]⟩
  | done | stuck => exact ⟨[], fun _ _ => rfl⟩

include hen in
theorem mix_few (c : Code) (n : Nat) (z : Cfg Nat Obj St) :
    ∃ L, ∀ r, On L r R → steps (c.step (Mix O op' en' r)) n z = steps (c.step (Mix O op' en' R)) n z := by
  induction n generalizing z with
  | zero => exact ⟨[], fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨L, k⟩ := step_few hop hen c z
    obtain ⟨M, k'⟩ := ih (c.step (Mix O op' en' R) z)
    exact ⟨L ++ M, fun r a => by simp only [steps]; rw [k r a.left]; exact k' r a.right⟩
end

/-- **`n` instructions call finitely often.** -/
theorem steps_few (C : Crypto) (R : Runner) (f : Fn) (y : Yield) (c : Code) (n : Nat) (z : Cfg Nat Obj St) :
    ∃ L, ∀ r, On L r R → steps (c.step (prims C r f y)) n z = steps (c.step (prims C R f y)) n z :=
  mix_few (O := prims C R f y) (op' := fun r => (prims C r f y).op) (en' := fun r => (prims C r f y).enter)
    (op_few C R f y) (enter_few C R f y) c n z
end BCRun
