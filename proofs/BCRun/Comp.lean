import BCRun.Gens2
import BCRun.Mark

set_option autoImplicit false

/-! List and set comprehensions with one `for` and no condition, evaluated in place. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen

theorem thenE_thenE {A B D : Type} (r : RE A) (f : A → St → RE B) (g : B → St → RE D) :
    thenE (thenE r f) g = thenE r fun v s => thenE (f v s) g := by
  rcases r with _ | ⟨_ | _, _⟩ <;> rfl

attribute [bc_proc] Nat.reduceMul

section
variable (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)

/-- One round: the target takes the element, the value of `elt` is added to `acc`. -/
def compRound (k : CompKind) (acc : V) (t elt : Expr) (v : V) : SM Obj St (Flow Obj) := fun L s =>
  thenS (store O n sc t v cur L s) fun _ L s =>
    thenS (withL L ((evalE O n sc elt).val L cur s)) fun x L s =>
      thenS (withL L (some (O.opc k.add [acc, x] cur s))) fun _ L s => some (.ok .go, L, s)
@[bc] theorem compRound_app (k : CompKind) (acc : V) (t elt : Expr) (v : V) :
    compRound O n sc cur k acc t elt v L s =
      thenS (store O n sc t v cur L s) fun _ L s =>
        thenS (withL L ((evalE O n sc elt).val L cur s)) fun x L s =>
          thenS (withL L (some (O.opc k.add [acc, x] cur s))) fun _ L s => some (.ok .go, L, s) := rfl

/-- The local variables inside a comprehension: its targets are unbound. -/
def unbind (xs : List Name) (L : PyBC.Env Obj) : PyBC.Env Obj := fun x => if xs.contains x then none else L x
@[bc] theorem unbind_app (y x : Name) : unbind [y] L x = if x = y then none else L x := by
  unfold unbind; by_cases h : x = y <;> simp [h]

@[bc] theorem unbind_app2 (y z x : Name) : unbind [y, z] L x = if x = y then none else if x = z then none else L x := by
  unfold unbind; by_cases h : x = y <;> by_cases k : x = z <;> simp [h, k]

@[bc] theorem unbind_app3 (y z t x : Name) :
    unbind [y, z, t] L x = if x = y then none else if x = z then none else if x = t then none else L x := by
  unfold unbind; by_cases h : x = y <;> by_cases k : x = z <;> by_cases j : x = t <;> simp [h, k, j]

/-- The local variables of a comprehension are forgotten. -/
def forget (r : RS (Flow Obj)) : RE Unit :=
  match r with
  | none => none
  | some (.error e, _, s) => some (.error e, s)
  | some (.ok .go, _, s) => some (.ok (), s)
  | some (.ok (.ret _), _, _) => none
@[bc] theorem forget_go : forget (some (.ok .go, L, s)) = some (.ok (), s) := rfl
@[bc] theorem forget_error (e : V) : forget (some (.error e, L, s)) = some (.error e, s) := rfl

@[bc] theorem kind_new_list : CompKind.new .list = .list := rfl
@[bc] theorem kind_add_list : CompKind.add .list = .listAppend := rfl
@[bc] theorem kind_new_set : CompKind.new .set = .set := rfl
@[bc] theorem kind_add_set : CompKind.add .set = .setAdd := rfl

theorem val_comp_of (k : CompKind) (elt t : Expr) (x : Name) (xs : List Name) (it : Expr)
    (ht : (Gens.cons t it .nil .nil).targets = x :: xs) :
    (evalE O n sc (.comp k elt (.cons t it .nil .nil))).val L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s =>
        thenE (some (O.opc .iter [v] cur s)) fun i s =>
          thenE (some (O.opc k.new [] cur s)) fun acc s =>
            thenE (forget (thenS (withL (unbind (x :: xs) L) (some (O.opc .iter [i] cur s)))
              fun i L s => O.loop cur i (compRound O n (sc.within (x :: xs)) cur k acc t elt) n L s)) fun _ s =>
                some (.ok acc, s) := by
  have body : ∀ (acc i : V) (s : St), ownScope (x :: xs) L
      (evalGens O n (sc.within (x :: xs)) (.cons t it .nil .nil) (some i) (do
        let v ← lift fun L => (evalE O n (sc.within (x :: xs)) elt).val L cur
        let _ ← lift fun _ => O.call k.add [acc, v] cur
        pure .go) cur) s =
      forget (thenS (withL (unbind (x :: xs) L) (some (O.opc .iter [i] cur s)))
        fun i L s => O.loop cur i (compRound O n (sc.within (x :: xs)) cur k acc t elt) n L s) := by
    intro acc i s
    have e : ∀ m : SM Obj St (Flow Obj), ownScope (x :: xs) L m s = forget (m (unbind (x :: xs) L) s) := by
      intro m; unfold ownScope forget unbind
      rcases m (fun y => if (x :: xs).contains y then none else L y) s with _ | ⟨_ | _ | _, _, _⟩ <;> rfl
    rw [e]
    simp only [evalGens, sm_bind, sm_pure, sm_lift, thenS]
    have r : (fun v => (do
        store O n (sc.within (x :: xs)) t v cur
        if ← lift fun L => evalIfs O n (sc.within (x :: xs)) .nil L cur then (do
            let v ← lift fun L => (evalE O n (sc.within (x :: xs)) elt).val L cur
            let _ ← lift fun _ => O.call k.add [acc, v] cur
            pure .go)
          else pure .go : SM Obj St (Flow Obj))) = compRound O n (sc.within (x :: xs)) cur k acc t elt := by
      funext v L s
      simp only [compRound, sm_bind, sm_pure, sm_lift, evalIfs, em_pure, withL, thenS, ite_true]
      rfl
    rw [← r]; rfl
  simp only [evalE, EvE.of, ht, List.isEmpty_cons, Bool.false_eq_true, ite_false, em_bind]
  unfold evalFirst
  simp only [em_bind]
  refine (thenE_thenE _ _ _).trans ?_
  congr 1; funext v s
  show thenE (some (O.opc .iter [v] cur s)) _ = _
  congr 1; funext i s
  rw [em_bind]
  show thenE (some (O.opc k.new [] cur s)) _ = _
  congr 1; funext acc s
  rw [em_bind, body]
  rfl

@[bc] theorem val_comp (k : CompKind) (elt : Expr) (x : Name) (it : Expr) :
    (evalE O n sc (.comp k elt (.cons (.name x) it .nil .nil))).val L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s =>
        thenE (some (O.opc .iter [v] cur s)) fun i s =>
          thenE (some (O.opc k.new [] cur s)) fun acc s =>
            thenE (forget (thenS (withL (unbind [x] L) (some (O.opc .iter [i] cur s)))
              fun i L s => O.loop cur i (compRound O n (sc.within [x]) cur k acc (.name x) elt) n L s)) fun _ s =>
                some (.ok acc, s) := val_comp_of O n sc L cur s k elt (.name x) x [] it rfl

/-- `for x, z in it`: two targets. -/
@[bc] theorem val_comp2 (k : CompKind) (elt : Expr) (x z : Name) (it : Expr) :
    (evalE O n sc (.comp k elt (.cons (.tuple (.cons (.name x) (.cons (.name z) .nil))) it .nil .nil))).val L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s =>
        thenE (some (O.opc .iter [v] cur s)) fun i s =>
          thenE (some (O.opc k.new [] cur s)) fun acc s =>
            thenE (forget (thenS (withL (unbind [x, z] L) (some (O.opc .iter [i] cur s)))
              fun i L s => O.loop cur i (compRound O n (sc.within [x, z]) cur k acc
                (.tuple (.cons (.name x) (.cons (.name z) .nil))) elt) n L s)) fun _ s =>
                some (.ok acc, s) := val_comp_of O n sc L cur s k elt _ x [z] it rfl

/-- `for x, z, *t in it`. -/
@[bc] theorem val_comp3 (k : CompKind) (elt : Expr) (x z t : Name) (it : Expr) :
    (evalE O n sc (.comp k elt (.cons (.tuple (.cons (.name x) (.cons (.name z) (.cons (.starred (.name t)) .nil)))) it .nil .nil))).val
        L cur s =
      thenE ((evalE O n sc it).val L cur s) fun v s =>
        thenE (some (O.opc .iter [v] cur s)) fun i s =>
          thenE (some (O.opc k.new [] cur s)) fun acc s =>
            thenE (forget (thenS (withL (unbind [x, z, t] L) (some (O.opc .iter [i] cur s)))
              fun i L s => O.loop cur i (compRound O n (sc.within [x, z, t]) cur k acc
                (.tuple (.cons (.name x) (.cons (.name z) (.cons (.starred (.name t)) .nil)))) elt) n L s)) fun _ s =>
                some (.ok acc, s) := val_comp_of O n sc L cur s k elt _ x [z, t] it rfl

/-- `*x` as a target. -/
@[bc] theorem store_starred (e : Expr) (v : V) : store O n sc (.starred e) v cur L s = store O n sc e v cur L s := by
  simp only [store]
end

/-- `e[x] = v` -/
@[bc] theorem store_item (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St)
    (e : Expr) (x : Name) (v : V) : store O n sc (.subscript e (.name x)) v cur L s =
      thenS (withL L ((evalE O n sc e).val L cur s)) fun c L s =>
        thenS (withL L ((evalE O n sc (.name x)).val L cur s)) fun k L s =>
          thenS (withL L (some (O.opc .storeSubscr [v, c, k] cur s))) fun _ L s => some (.ok (), L, s) := by
  simp only [store, sm_bind, sm_lift]
  congr 1; funext c L s; simp only [sm_bind, sm_lift]
  congr 1; funext k L s; simp only [sm_bind, sm_lift]; rfl

/-- A dictionary display that is evaluated in one piece. -/
def isSmall (kvs : Exprs) : Bool := decide (kvs.count ≤ 2 * bigDict)
section
open Lean Meta Simp
simproc [bc] reduceIsSmall (isSmall _) := evalHead
end
@[bc] theorem val_dict (O : Ops Obj St) (n : Nat) (sc : Scope) (L : PyBC.Env Obj) (cur : Option V) (s : St) (kvs : Exprs)
    (h : isSmall kvs = true) : (evalE O n sc (.dict kvs)).val L cur s =
      thenE (evalEs O n sc kvs L cur s) fun vs s => some (O.opc .dict vs cur s) := by
  have h : kvs.count ≤ 2 * bigDict := of_decide_eq_true h
  simp only [evalE, EvE.of, h, ite_true, em_bind]
  rfl

/-- A display with two entries. -/
@[bc] theorem dict_two (a b c d : V) : (pairUp [a, b, c, d]).bind (dictMake []) = dictPut c d [(a, b)] := by
  show (dictPut c d [(a, b)]).bind some = _
  cases dictPut c d [(a, b)] <;> rfl

section
open Lean Elab Tactic Meta

/-- Name the present local variables, the largest environment that is written out: `vars L hL`. After it one states
what the variables are that are still used, `have : L x = some v := by subst hL; simp only [bc]`. -/
elab "vars" z:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  let some out := goal.getAppArgs.back? | throwError "no evaluation"
  let some t := out.find? fun t => t.isAppOf ``PyBC.Env.set && 4 ≤ t.getAppNumArgs && t.getAppNumArgs ≤ 5 && !t.hasLooseBVars
    | throwError "the variables are not written out"
  let t := if t.getAppNumArgs == 5 then t.appFn! else t
  let out' ← kabstract out t
  nameTerm g t (.app goal.appFn! out') z h
end

end BCRun
