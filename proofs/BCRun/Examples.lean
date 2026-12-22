import BCRun.Step

set_option autoImplicit false

/-!
Three small programs, one for each rule about a block: how a proof with it looks. The programs are source trees
written here; they are not parts of the controller.
-/
namespace BCRun.Examples
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref transaction cleanup attempt setAttr)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- `self.db.execute("DELETE FROM intent")` -/
def drop : Stmt := .expr (.call (.attr (.attr (.name n!"self") n!"db") n!"execute")
  (.cons (.const (.str n!"DELETE FROM intent")) .nil) [] .nil)

def sc : Scope := ⟨[n!"self", n!"error", n!"exc"], [], [], []⟩

section
variable (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref) (a : Adr) (n : Nat)
  (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n)

def L0 (a : Adr) : PyBC.Env Obj := bindAll [n!"self"] [.obj (.ref a.obj)]

/-- `with transaction(self.db): self.db.execute("DELETE FROM intent")` -/
def block : Stmt :=
  .with_ (.cons (.call (.name n!"transaction") (.cons (.attr (.name n!"self") n!"db") .nil) [] .nil) .absent .nil)
    (.cons drop .nil)

/-- The rule `txn_with`: the body of the block is proved from `beginSt`, with the transaction open. -/
theorem block_ends (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w) (e : Ep s w r a n)
    (ht : s.txns.lookup a.db = none) :
    Done (EndsL q s.txns (transaction (.store r) (Host.Sql.setIntent r none)) w (supply s.env)
        (fun _ fl L' s' w' => fl = .go ∧ L' = L0 a ∧ Files s'.world w') (fun _ s' w' => Files s'.world w'))
      (evalS (prims C (call C d) .Endpoint_open y) 0 sc block none (L0 a) s) := by
  have fs := f.store
  have ho := e.obj
  have hc := e.conn
  ev [L0, block]
  refine Done.weaken (txn_with (K := fun _ fl L _ _ => fl = .go ∧ L = L0 a) (E := fun _ _ _ => True)
    h hq f hc ht (by ev [h, ho]) ?_) (fun _ _ _ _ _ ⟨f, _, _, k, _⟩ => ⟨k.1, k.2, f⟩) (fun _ _ _ x => x.1)
  intro e1 q1 u1
  ev [h, ho, hc, drop]
  disk e2 he
  · rcases hx : s.world.store r with _ | x
    · ev [h, hx]
      exact Ends.exc he.supply h (he.next q1) (isExc _ _) (.fails (by val [fs, hx])) ⟨rfl, f⟩
    · ev [h, hx]
      exact Ends.ret he.supply h (he.next q1) (.done (by val [fs, hx])) ⟨⟨rfl, f.putStore⟩, rfl, rfl⟩
  · ev [h]
    exact Ends.refused he q1 rfl h (isExc _ _) (fun nq => .refused nq) ⟨rfl, f⟩
  · ev []
    exact Ends.lost he q1 rfl rfl (fun nq => .lost nq) f.undone

/-- `self.closed = True` -/
def shut : Stmt := .assign (.cons (.attr (.name n!"self") n!"closed") .nil) (.const (.bool true))

/-- `try: self.db.execute(..)` with `except BaseException: self.closed = True; raise`. The protected part and the
handler are straight lines, so no rule is needed: the evaluation goes through the handler. -/
example :
    Done (EndsL q s.txns (cleanup (Host.Sql.setIntent r none) (setAttr r fun h => {h with closed := true})) w
        (supply s.env) (fun _ fl _ s' w' => fl = .go ∧ Files s'.world w') (fun _ s' w' => Files s'.world w'))
      (evalS (prims C (call C d) .Endpoint_open y) 0 sc
        (.try_ (.cons drop .nil) (.cons (.name n!"BaseException") none (.cons shut (.cons (.raise .absent .absent) .nil)) .nil)
          .nil .nil) none (L0 a) s) := by
  have fs := f.store
  have ho := e.obj
  have hc := e.conn
  ev [h, ho, hc, L0, drop, shut]
  disk e2 he
  · rcases hx : s.world.store r with _ | x
    · ev [h, ho, hx]
      exact Ends.exc he.supply h (he.next hq) (isExc _ _)
        (.cleanup_then (.fails (by val [fs, hx])) (.bind .memory .raise)) (by exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩)
    · ev [h, hx]
      exact Ends.ret he.supply h (he.next hq) (.cleanup_ok (.done (by val [fs, hx]))) ⟨rfl, f.putStore⟩
  · ev [h, ho]
    exact Ends.refused he hq rfl h (isExc _ _)
      (fun nq => .cleanup_then (.refused nq) (.bind .memory .raise)) (by exact ⟨f.store, f.anchor, f.staged, f.stagedAnchor, f.policy, f.site⟩)
  · ev [h, ho]
    exact Ends.lost he hq rfl rfl (fun nq => .cleanup_died (.lost nq)) f.undone

/-- `try: with transaction(self.db): ..` with `except Exception as exc: error = exc`. The block is no straight
line, so `try_attempt` puts the statement about it in front of the handler. The handler sees some exception of a
class under `Exception`; the class itself is not known. -/
example (ht : s.txns.lookup a.db = none) :
    Done (EndsL q s.txns (attempt (transaction (.store r) (Host.Sql.setIntent r none))) w (supply s.env)
        (fun b fl L' s' w' => fl = .go ∧ Files s'.world w' ∧ (b = true ↔ L' n!"error" = none))
        (fun _ s' w' => Files s'.world w'))
      (tryS (fun e L s => evalHs (prims C (call C d) .Endpoint_open y) 0 sc (.cons (.name n!"Exception") (some n!"exc")
          (.cons (.assign (.cons (.name n!"error") .nil) (.name n!"exc")) .nil) .nil) e L s)
        (fun L s => evalSs (prims C (call C d) .Endpoint_open y) 0 sc .nil none L s)
        (evalS (prims C (call C d) .Endpoint_open y) 0 sc block none (L0 a) s)) := by
  refine try_attempt (block_ends q C d y s w r a n h hq f e ht) ?_ ?_ ?_
  · intro fl L s1 w1 h1 q1 ⟨hf, hL, f1⟩
    subst hf hL
    ev []
    exact Ends.returns h1 q1 (.pure _) ⟨rfl, f1, by simp [L0, bindAll, PyBC.Env.set]⟩
  · intro v L s1 w1 h1 q1 ⟨c, args, hv, hc⟩ f1
    subst hv
    ev [h1, hc]
    exact Ends.returns h1 q1 (.pure _) ⟨rfl, f1, by simp [PyBC.Env.set]⟩
  · intro v L s1 h1
    ev [h1]
    exact ⟨_, _, rfl⟩
end

end BCRun.Examples
