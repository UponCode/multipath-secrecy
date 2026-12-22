import BCRun.Rolled
import BCRun.Mark
import BCRun.Comp
import BCRun.Lists
import BCRun.Answers
import BCRun.Raw.takeChunk
import BCRun.Raw.successor

set_option autoImplicit false

/-! `Endpoint.take_over`: the nested functions, and the answers that spend the carrying key only. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Slot)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def takeOver_sc : Scope := ⟨[n!"ticket", n!"new_store", n!"new_anchor", n!"record", n!"count", n!"carrier", n!"payload",
  n!"other", n!"refused", n!"chunk", n!"expected", n!"cipher", n!"claimed", n!"text", n!"head", n!"fields", n!"names",
  n!"identifiers", n!"label", n!"chunks", n!"seed", n!"key", n!"masks", n!"receipt", n!"name"],
  [n!"self", n!"block"], [], Endpoint_takeOver_around.imports⟩

theorem takeOver_scope : Endpoint_takeOver_src.scope Endpoint_takeOver_around = takeOver_sc := rfl

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (cur : Option V) (L : PyBC.Env Obj) (s : St)

/-- `def x(..)` with defaults: the new function is an ordinary local. -/
theorem s_def (id : Nat) (x : Name) (ps : List Name) (d : Expr) (ds : Exprs) (body : Stmts) (h : sc.kind x = .fast) :
    evalS O n sc (.def_ id x ps (.cons d ds) body) cur L s =
      thenS (thenS (withL L ((evalE O n sc (.tuple (.cons d ds))).val L cur s)) fun t L s =>
        thenS (withL L (O.makeFun id ((Src.fn ps body).closure sc.all) L cur s)) fun f L s =>
          withL L (some (O.opc (.setFunAttr 1) [t, f] cur s))) fun v L s => some (.ok .go, L.set x (some v), s) := by
  simp only [evalS, sm_bind, sm_lift]
  congr 1
  · congr 1; funext t L s; simp only [sm_bind, sm_lift]; congr 1
  · funext v L s; simp only [sm_bind, Ops.bindName, h]; rfl
end

/-- `def refused(reason, final=False)`: the function keeps the cell of `self`. -/
theorem takeOver_def (C : Crypto) (d : Nat) (y : Yield) (L : PyBC.Env Obj) (s : St) (c : Nat) (hs : s.mode = .live)
    (h : L n!"self" = some (.obj (.ref c))) :
    evalS (prims C (call C (d + 4)) Fn.Endpoint_takeOver y) 6 takeOver_sc
      (.def_ 0 n!"refused" [n!"reason", n!"final"] (.cons (.const (.bool false)) .nil) Endpoint_takeOver_0_body) none L s =
    some (.ok .go, L.set n!"refused" (some (.obj (.inner .Endpoint_takeOver 0 [.obj (.ref c)] [boolV false]))), s) := by
  rw [s_def _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  have e : (Src.fn [n!"reason", n!"final"] Endpoint_takeOver_0_body).closure takeOver_sc.all = [n!"self"] := rfl
  rw [e]
  simp only [bc, *]

/-- The end of a `_step` block does not touch an answer that was made in it. -/
theorem AnswerV.later {a : Adr} {s0 s s' : St} {x : Host.Answer} {v : V} (h : AnswerV s0 s x v) (l : Later a s s')
    (own : ∀ i, s0.next ≤ i → i ≠ a.obj ∧ i ≠ a.db) : AnswerV s0 s' x v := by
  obtain ⟨i, kvs, h1, h2, h3, h4, h5⟩ := h
  exact ⟨i, kvs, h1, (l.cells i h4 (own i h3).1 (own i h3).2).trans h2, h3, Nat.lt_of_lt_of_le h4 l.next, h5⟩

/-- What `refused` has written: the row of `intent` is gone. -/
def Cleared (r : Ref) (a : Adr) (s s' : St) : Prop :=
  ∃ z, s.world.store r = some z ∧ s'.world.store r = some {z with intent := none} ∧
    (z.intent = none → s'.cell a.db = s.cell a.db)

/-- `refused` has two parameters, the second one is `final`. -/
@[bc] theorem refused_nargs : Endpoint_takeOver_0_code.nargs = 2 := rfl
@[bc] theorem refused_final : Endpoint_takeOver_0_code.slots[2 - 1]? = some n!"final" := rfl

/-- A call with one argument: `final` has its default value. -/
theorem refused_args (reason : V) :
    List.drop ([reason].length + [Val.lit (Const.bool false) (X := Obj)].length - Endpoint_takeOver_0_code.nargs) [Val.lit (Const.bool false) (X := Obj)] =
      [.lit (.bool false)] := rfl

theorem refused_args2 (reason final : V) :
    List.drop ([reason, final].length + [Val.lit (Const.bool false) (X := Obj)].length - Endpoint_takeOver_0_code.nargs)
      [Val.lit (Const.bool false) (X := Obj)] = [] := rfl

/-- The dictionary that `refused` returns. -/
theorem refused_dict (reason final : V) :
    (pairUp [strV n!"state", strV n!"ticket_refused", strV n!"role", strV n!"taker", strV n!"reason", reason, strV n!"final", final]).bind
        (dictMake []) =
      some [(strV n!"state", strV n!"ticket_refused"), (strV n!"role", strV n!"taker"), (strV n!"reason", reason), (strV n!"final", final)] := by
  simp only [pairUp, Option.map_some, Option.bind_some, dictMake, bc]

/-- `refused(reason, final)`: the answer `ticket_refused`. `c` is the cell of `self`. -/
theorem raw_refused (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (c : Nat) (hc : s.cell c = some (.var (some (.obj (.ref a.obj))))) (reason : V) (final : V) :
    Ends q s.txns (Host.Sql.setIntent r none) w (supply s.env)
      (fun _ v s' w' => AnswerV s s' ⟨.refused, []⟩ v ∧ Post r a n s w s' w' ∧ Cleared r a s s')
      (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_takeOver (some 0) y [reason, final] [.obj (.ref c)] s) := by
  refine of_tree Endpoint_takeOver_0_same C d .Endpoint_takeOver (some 0) rfl y _ _ s
    (Endpoint_takeOver_0_src.scope Endpoint_takeOver_0_around)
    [n!"reason", n!"final", n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  parts e
  have fs := f.store
  ev [Endpoint_takeOver_0_src, Src.eval, Endpoint_takeOver_0_body, h, hc]
  go
  simp only [Host.Sql.setIntent, tr]
  op e2
  rcases hx : s.world.store r with _ | x
  · go
    raises (.fails (by val [fs, hx])), (by posts f)
  rw [← hm_bind_pure (Host.access _)]
  tr1 [fs, hx]
  have hd := refused_dict reason final
  simp only [strV] at hd
  rcases hi : x.intent with _ | z
  · have hs : ({x with intent := none} : Host.Store) = x := by rw [← hi]
    go
    returns (.pure _), ⟨⟨s.next + 1, _, rfl, by go; rfl, by omega, by go; omega, by go; rfl, .inl rfl⟩, by posts (f.putSame hx), x, hx,
      by go, fun _ => by go⟩
  · go
    returns (.pure _), ⟨⟨s.next + 1, _, rfl, by go; rfl, by omega, by go; omega, by go; rfl, .inl rfl⟩, by posts f.putStore, x, hx,
      by go, fun g => absurd g (by rw [hi]; exact nofun)⟩

/-! ### The three generator expressions -/

/-- `any(self._sends(n) for n in names)` -/
def takeOver_gen1 (C : Crypto) (k c : Nat) (s : St) {r : Ref} {h : Host.Handle} {a : Adr} (hc : c ≠ k) (hk : a.obj ≠ k)
    (h1 : s.cell c = some (.var (some (.obj (.ref a.obj))))) (h2 : s.cell a.obj = some (.inst .Store (epFields r h a)))
    (hr : h.role = .bob) (names : List Nat) :
    GenOf C .Endpoint_takeOver 1 [.obj (.ref c)] k s (names.map nat) (fun _ => boolV false) where
  tgt := .name n!"n"
  itr := .name n!"names"
  elt := Endpoint_takeOver_1_elt
  cx := Endpoint_takeOver_1_around
  c := Endpoint_takeOver_1_code
  same := Endpoint_takeOver_1_same
  code := rfl
  sc := (Endpoint_takeOver_1_src.scope Endpoint_takeOver_1_around)
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"self"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"self" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (.obj (.ref a.obj)))) := by rw [hj c hc, h1]
    have hy : t.cell a.obj = some (.inst .Store (epFields r h a)) := by rw [hj _ hk, h2]
    refine ⟨PyBC.Env.set L n!"n" (some (nat p)), ?_, by simp only [bc], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_takeOver_1_elt, ht, hL, hx, hy, hr]

/-- `any(row is None for row in chunks)` -/
def rowIsNone (v : V) : V := boolV (Ops.isNone v)
def takeOver_gen2 (C : Crypto) (k : Nat) (s : St) (rows : List V) :
    GenOf C .Endpoint_takeOver 2 [] k s rows rowIsNone where
  tgt := .name n!"row"
  itr := .name n!"chunks"
  elt := Endpoint_takeOver_2_elt
  cx := Endpoint_takeOver_2_around
  c := Endpoint_takeOver_2_code
  same := Endpoint_takeOver_2_same
  code := rfl
  sc := (Endpoint_takeOver_2_src.scope Endpoint_takeOver_2_around)
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    refine ⟨PyBC.Env.set L n!"row" (some v), ?_, by simp only [bc], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_takeOver_2_elt, rowIsNone]

/-- The element of `b"".join(row[0][:block] for row in chunks)`. -/
def headOf (v : V) : V :=
  match v with
  | .tup [.lit (.bytes b)] => bytesV ((decB b).take 1024)
  | _ => noneV
def takeOver_gen3 (C : Crypto) (k c : Nat) (s : St) (hc : c ≠ k) (h1 : s.cell c = some (.var (some (nat 1024)))) (rows : List Bytes) :
    GenOf C .Endpoint_takeOver 3 [.obj (.ref c)] k s (rows.map fun x => .tup [bytesV x]) headOf where
  tgt := .name n!"row"
  itr := .name n!"chunks"
  elt := Endpoint_takeOver_3_elt
  cx := Endpoint_takeOver_3_around
  c := Endpoint_takeOver_3_code
  same := Endpoint_takeOver_3_same
  code := rfl
  sc := (Endpoint_takeOver_3_src.scope Endpoint_takeOver_3_around)
  scope := rfl
  plain := rfl
  first := rfl
  xs := [dot0, n!"block"]
  names := rfl
  count := rfl
  value := by
    intro run y v hv L t ha ht hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    have hL : L n!"block" = some (.obj (.ref c)) := ha _ (by decide)
    have hx : t.cell c = some (.var (some (nat 1024))) := by rw [hj c hc, h1]
    refine ⟨PyBC.Env.set L n!"row" (some (.tup [bytesV p])), ?_, by simp only [bc], ?_⟩
    · intro x hx
      rw [env_set, ite_eq_right (fun e => hx (by rw [e]; decide))]
      exact ha x hx
    simp only [bc, Endpoint_takeOver_3_elt, ht, hL, hx, headOf, Host.slice, List.drop_zero, Nat.sub_zero]

end BCRun
