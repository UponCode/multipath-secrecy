import BCRun.Txn2

set_option autoImplicit false

/-!
`stmt h`: `piece` for the statement in front of the rest, whatever it is. It is for an `if` whose two branches both go on: with
the statement as a piece the rest is proved once.
-/
namespace BCRun
open PyBC hiding cleanup
open Lean Elab Tactic Meta

/-- The body of the `try` statement at the head of the list. -/
def tryBody : Stmts → Stmts
  | .cons (.try_ b _ _ _) _ => b
  | _ => .nil

/-- The statements without the first `n`. -/
def dropS : Nat → Stmts → Stmts
  | 0, b => b
  | n + 1, .cons _ b => dropS n b
  | _ + 1, .nil => .nil
/-- The body of the `with` block in front. -/
def withBody : Stmts → Stmts
  | .cons (.with_ _ b) _ => b
  | _ => .nil

/-- The statement in front of the rest: `X` in `thenS X (next ..)`. -/
def frontStmt (g : Lean.Expr) : Option Lean.Expr :=
  (g.find? fun t => t.isApp && t.appArg!.isAppOf ``BCRun.next && t.getAppFn.isConstOf ``thenS && !t.hasLooseBVars).map
    fun t => t.appFn!.appArg!

/-- `hold T hT`: the statements behind the one in front are called `T`, so that `go` stops there. -/
elab "hold" T:ident hT:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := g.find? fun t => t.isAppOf ``BCRun.next && !t.hasLooseBVars && t.getAppNumArgs ≥ 1
    | throwError "no statement follows"
  let (_, _, g) ← (← getMainGoal).generalizeHyp #[{expr := t.getAppArgs[0]!, xName? := T.getId, hName? := hT.getId}] #[]
  replaceMainGoal [g]

/-- `piece` (in a function body) and `lpiece` (inside a piece) for the statement in front. -/
elab "stmt" h:term : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some t := frontStmt g | throwError "no statement is to be decided"
  let some goal := g.find? fun t => t.isAppOf ``Ends || t.isAppOf ``EndsL
    | throwError "the goal is not about `Ends`"
  let args := goal.getAppArgs
  let k := if goal.isAppOf ``Ends then 2 else 1
  let run ← whnfR args[k + 2]!
  let run := if run.isAppOfArity ``Bind.bind 6 then run.getArg! 4 else run
  let p ← mkAppM ``EndsL #[args[k]!, args[k + 1]!, run, args[k + 3]!, args[k + 4]!]
  let (ks, _, _) ← forallMetaBoundedTelescope (← inferType p) 2
  let ty ← mkAppM ``Done #[mkAppN p ks, t]
  let (e, gs) ← elabTermWithHoles h ty `stmt (allowNaturalHoles := true)
  let e ← instantiateMVars e
  let g ← getMainGoal
  let g ← g.assert `hpiece (← instantiateMVars (← inferType e)) e
  let (_, g) ← g.intro `hpiece
  replaceMainGoal (gs ++ [g])
  let some out := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs.back?
    | throwError "the goal is not `Done`"
  let f := .lam `o (← inferType t) (← kabstract (← instantiateMVars out) t) .default
  let f ← Term.exprToSyntax f
  let hp := mkIdent `hpiece
  for _ in gs do evalTactic (← `(tactic| rotate_left))
  evalTactic (← `(tactic| focus (
    first
      | refine Done.seq (F := $f) $hp ?_ ?_ ?_
      | refine Done.congr (hm_bind_pure _).symm (Done.seq (F := $f) $hp ?_ ?_ ?_)
      | refine Done.seqL (F := $f) $hp ?_ ?_ ?_
      | refine Done.congrL (hm_bind_pure _).symm (Done.seqL (F := $f) $hp ?_ ?_ ?_)
    all_goals clear $hp
    all_goals beta_target
    rotate_left
    · intro _ _ _ _ _ _ hx hE
      first
        | refine ⟨_, rfl, hx, ?_⟩
        | refine ⟨_, _, rfl, hx, ?_⟩
      revert hE
      first | exact id | intro hE
    · intro _ _ _ _
      first
        | exact ⟨_, rfl⟩
        | exact ⟨_, _, rfl⟩)))
  for _ in gs do evalTactic (← `(tactic| rotate_right))

end BCRun
