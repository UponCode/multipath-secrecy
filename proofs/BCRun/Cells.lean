import BCRun.Lib3

set_option autoImplicit false

/-! Variables that a function shares with its nested functions: they live in cells of the heap. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto)

section
variable (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

@[bc] theorem makeCells_nil : (prims C run f y).makeCells [] L s = (L, s) := rfl
@[bc] theorem makeCells_cons (x : Name) (xs : List Name) (h : s.mode = .live) :
    (prims C run f y).makeCells (x :: xs) L s =
      (prims C run f y).makeCells xs (PyBC.Env.set L x (some (.obj (.ref s.next)))) (s.alloc (.var (L x))) := by
  rw [Ops.makeCells]
  have : s.mode.isLive = true := by rw [h]; rfl
  simp only [prims, this, ite_true]

/-- The contents of the cell of a variable. -/
def varOf (c : Option Cell) : Option V :=
  match c with
  | some (.var v) => v
  | _ => none
@[bc] theorem varOf_var (v : Option V) : varOf (some (.var v)) = v := rfl
/-- Reading the variable `x` whose cell is `c`. -/
def readShared (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (x : Name) (cur c : Option V) (s : St) : RE V :=
  match c with
  | some (.obj (.ref i)) => readLocal (prims C run f y) x cur (varOf (s.cell i)) s
  | some (.obj (.fixed v)) => readLocal (prims C run f y) x cur (some v) s
  | some _ | none => readLocal (prims C run f y) x cur none s
@[bc] theorem readShared_ref (x : Name) (i : Nat) :
    readShared C run f y x cur (some (.obj (.ref i))) s = readLocal (prims C run f y) x cur (varOf (s.cell i)) s := rfl
@[bc] theorem load_shared (x : Name) (h : sc.kind x = .cell) :
    (prims C run f y).loadName sc x L cur s = readShared C run f y x cur (L x) s := by
  unfold Ops.loadName readShared; rw [h]
  dsimp only
  rcases hL : L x with _ | v
  · simp only [raise_app]; rfl
  · have main : ∀ c : Option V, (prims C run f y).cellGet v s = c →
        (match (prims C run f y).cellGet v s with
          | some v => some (.ok v, s)
          | none => (prims C run f y).raise (.unbound x) [] cur s : RE V) = readLocal (prims C run f y) x cur c s := by
      intro c hc; rw [hc]
      cases c
      · simp only [raise_app]; rfl
      · rfl
    rcases v with c | vs | o
    · exact main none rfl
    · exact main none rfl
    · cases o with
      | ref i =>
        have e : (prims C run f y).cellGet (.obj (.ref i)) s = varOf (s.cell i) := by
          unfold varOf; simp only [prims]
          rcases s.cell i with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
        dsimp only
        rw [e]
        cases varOf (s.cell i)
        · simp only [raise_app]; rfl
        · rfl
      | fixed v => exact main (some v) rfl
      | _ => exact main none rfl

/-- Assignment to a shared variable whose cell is `c`. -/
def putShared (C : Crypto) (run : Runner) (f : Fn) (y : Yield) (x : Name) (v : V) (cur c : Option V)
    (L : PyBC.Env Obj) (s : St) : RS Unit :=
  match c with
  | some c => some (.ok (), L, (prims C run f y).cellSet c (some v) s)
  | none => withL L (some (raised ((prims C run f y).opc (.unbound x) [] cur s)))
@[bc] theorem store_shared (n : Nat) (x : Name) (v : V) (h : sc.kind x = .cell) :
    store (prims C run f y) n sc (.name x) v cur L s = putShared C run f y x v cur (L x) L s := by
  simp only [store, Ops.bindName, h]
  unfold putShared
  cases L x
  · simp only [sm_lift, raise_app]
  · rfl
@[bc] theorem putShared_ref (x : Name) (v : V) (i : Nat) (hs : s.mode = .live) :
    putShared C run f y x v cur (some (.obj (.ref i))) L s = some (.ok (), L, s.setCell i (.var (some v))) := by
  have : s.mode.isLive = true := by rw [hs]; rfl
  simp only [putShared, prims, this, ite_true]
end

/-- `of_tree` for a function with shared variables. -/
theorem of_tree_shared {src : Src} {cx : Around} {c : Code} (same : SameRuns src cx c) {P : Res St → Prop}
    (C : Crypto) (d : Nat) (f : Fn) (i : Option Nat) (hc : codeOf f i = some c) (y : Yield)
    (args cells : List V) (s : St) (sc : Scope) (xs : List Name) (yld : Bool) (n : Nat)
    (ha : args.length = src.params.length) (hl : cells.length = (src.closure cx.outer).length)
    (hs : src.scope cx = sc) (hy : src.info.yld = yld) (hx : src.params ++ src.closure cx.outer = xs)
    (h : Done P (wrap yld (prims C (call C d) f y).opc
      (src.eval (prims C (call C d) f y) n sc
        ((prims C (call C d) f y).makeCells sc.cell (bindAll xs (args ++ cells)) s).1
        ((prims C (call C d) f y).makeCells sc.cell (bindAll xs (args ++ cells)) s).2))) :
    P (call C (d + 1) f i y args cells s) := by
  subst hy hx hs
  obtain ⟨⟨r, t⟩, h, hp⟩ := h
  have : ∃ o, src.run (prims C (call C d) f y) cx args cells s n = some (o, t) ∧ give o t = (r, t) := by
    unfold Src.run
    dsimp only
    revert h
    unfold wrap
    rcases src.eval (prims C (call C d) f y) n (src.scope cx) _ _ with _ | ⟨r1, L1, s1⟩
    · simp
    · rcases r1 with e | fl
      · dsimp only
        split
        · rcases (prims C (call C d) f y).opc .stopIter [e] none s1 with ⟨_ | _, _⟩ <;>
            · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨_, rfl, rfl⟩
        · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, rfl, rfl⟩
      · cases fl <;>
          · intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, rfl, rfl⟩
  obtain ⟨o, h1, h2⟩ := this
  rw [call_src same C d f i hc y args cells s ha hl h1, h2]
  exact hp

end BCRun
