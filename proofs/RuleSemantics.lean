import StreamRules

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.Parsed

/-!
Operational rules for the parsed Python subset on exact natural-number
arguments after default application. Only the selected branch is executed.
The translation from CPython ASTs is checked separately by scripts/rule_ast.py.
-/

inductive Executes (v : Inputs) : Expr → Nat → Prop where
  | atom (x : Term) : Executes v (.atom x) (x.read v)
  | yes {x y : Term} {t f : Expr} {n : Nat} :
      x.read v < y.read v → Executes v t n → Executes v (.cond t x y f) n
  | no {x y : Term} {t f : Expr} {n : Nat} :
      y.read v ≤ x.read v → Executes v f n → Executes v (.cond t x y f) n

theorem total (v : Inputs) (e : Expr) : Executes v e (evaluate v e) := by
  induction e with
  | atom x => exact .atom x
  | cond t x y f ht hf =>
    by_cases h : x.read v < y.read v
    · simpa [evaluate,h] using (Executes.yes (f := f) h ht)
    · simpa [evaluate,h] using (Executes.no (t := t) (Nat.le_of_not_lt h) hf)

theorem deterministic {v : Inputs} {e : Expr} {n : Nat} (h : Executes v e n) :
    n = evaluate v e := by
  induction h with
  | atom => rfl
  | yes b _ ih => simp [evaluate,b,ih]
  | no b _ ih => simp [evaluate,Nat.not_lt_of_ge b,ih]

theorem exact_rules (v : Inputs) (r : DecisionTree) (n : Nat) :
    Executes v (lower r) n ↔ n = run v r := by
  rw [← compile_correct]
  exact ⟨deterministic,fun h => h.symm ▸ total v (lower r)⟩

-- Parsed rules
def receive_action : Expr :=
  (.cond
    (.cond
      (.cond
        (.cond
          (.atom (.lit 3)) (.lit 0) .e
          (.atom (.lit 2))) (.lit 0) .d
        (.atom (.lit 1))) .a .c
      (.atom (.lit 1))) (.lit 0) .b
    (.atom (.lit 0)))

theorem receive_action_exact (v : Inputs) (n : Nat) :
    Executes v receive_action n ↔ n = run v receiveDecisionTree :=
  exact_rules v receiveDecisionTree n

def answer_action : Expr :=
  (.cond
    (.cond
      (.cond
        (.atom (.lit 3)) (.lit 0) .c
        (.atom (.lit 2))) (.lit 0) .b
      (.atom (.lit 1))) (.lit 0) .a
    (.atom (.lit 0)))

theorem answer_action_exact (v : Inputs) (n : Nat) :
    Executes v answer_action n ↔ n = run v answerDecisionTree :=
  exact_rules v answerDecisionTree n

def fence_floor : Expr :=
  (.cond
    (.atom .b) .a .b
    (.atom .a))

theorem fence_floor_exact (v : Inputs) (n : Nat) :
    Executes v fence_floor n ↔ n = run v fenceDecisionTree :=
  exact_rules v fenceDecisionTree n

def at_least : Expr :=
  (.cond
    (.atom (.lit 0)) .a .b
    (.atom (.lit 1)))

theorem at_least_exact (v : Inputs) (n : Nat) :
    Executes v at_least n ↔ n = run v progressDecisionTree :=
  exact_rules v progressDecisionTree n

def batch_ok : Expr :=
  (.cond
    (.cond
      (.cond
        (.cond
          (.atom (.lit 1)) (.lit 0) .d
          (.atom (.lit 0))) (.lit 0) .c
        (.atom (.lit 0))) (.lit 0) .b
      (.atom (.lit 0))) (.lit 0) .a
    (.atom (.lit 0)))

theorem batch_ok_exact (v : Inputs) (n : Nat) :
    Executes v batch_ok n ↔ n = run v batchDecision :=
  exact_rules v batchDecision n

def may_publish : Expr :=
  (.cond
    (.atom (.lit 0)) (.lit 0) .a
    (.cond
      (.cond
        (.cond
          (.cond
            (.atom (.lit 1)) (.lit 0) .e
            (.atom (.lit 0))) (.lit 0) .d
          (.atom (.lit 0))) (.lit 0) .c
        (.atom (.lit 0))) (.lit 0) .b
      (.atom (.lit 0))))

theorem may_publish_exact (v : Inputs) (n : Nat) :
    Executes v may_publish n ↔ n = run v publishDecision :=
  exact_rules v publishDecision n

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.Parsed
