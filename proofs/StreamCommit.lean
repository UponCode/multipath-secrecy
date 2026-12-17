import StreamPublication

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Commit
open Publication

/-!
Projection of a single registered pair. A commit is a single transaction,
including all spent names. A lost response can hide the whole batch. A
pre-commit interruption has no effect. The order of the spent rows is ghost
state. A block is identified by epoch and name, not by its secret contents.
-/

abbrev Block := Nat × Nat

structure Ledger where
  site : Site
  stamp : Nat
  spent : List Block

structure Request where
  kind : Nat
  owner : Nat
  point : Point
  expected : List Nat
  successor : Nat
  names : List Nat

def initial : Ledger := ⟨⟨⟨0,0,0,0⟩,0,false⟩,1,[]⟩

def blocks (r : Request) : List Block := r.names.map fun n => (r.point.epoch,n)

def permits (s : Ledger) (r : Request) : Bool :=
  if r.kind = 3 then true
  else decide (r.kind ≤ 2) && s.stamp ∈ r.expected &&
    accepts s.site r.owner r.point (r.kind == 1) &&
    (r.kind != 1 || r.owner != 0) &&
    (r.kind != 2 || (r.successor != 0 && r.successor != s.stamp &&
      decide ((blocks r ++ s.spent).Nodup)))

def written (s : Ledger) (r : Request) : Ledger :=
  match r.kind with
  | 1 => {s with site := update s.site (.claim r.owner r.point)}
  | 2 => ⟨update s.site (.publish r.owner r.point), r.successor, blocks r ++ s.spent⟩
  | 3 => {s with site := update s.site .revoke}
  | _ => s

def commit (s : Ledger) (r : Request) : Ledger :=
  if permits s r then written s r else s

theorem wrong_history (s : Ledger) (r : Request) (ordinary : r.kind ≠ 3)
    (missing : s.stamp ∉ r.expected) : permits s r = false := by
  simp [permits,ordinary,missing]

theorem publish_unique (s : Ledger) (r : Request) (pub : r.kind = 2)
    (ok : permits s r = true) : (blocks r ++ s.spent).Nodup := by
  simp [permits,pub] at ok
  exact ok.2.2

theorem committed (s : Ledger) (r : Request) (pub : r.kind = 2)
    (ok : permits s r = true) :
    (commit s r).stamp = r.successor ∧ (commit s r).spent = blocks r ++ s.spent := by
  simp [commit,ok,written,pub]

structure Call where
  request : Request
  durable : Bool
  response : Bool

def advance (s : Ledger) (c : Call) : Ledger :=
  if c.durable then commit s c.request else s

def returned (s : Ledger) (c : Call) : List Block :=
  if c.durable && c.response && permits s c.request && c.request.kind == 2 then
    blocks c.request
  else []

def outputs (s : Ledger) : List Call → List Block
  | [] => []
  | c :: cs => returned s c ++ outputs (advance s c) cs

theorem unchanged (s : Ledger) (r : Request) (h : r.kind ≠ 2) :
    (commit s r).spent = s.spent := by
  unfold commit
  split
  · unfold written
    split <;> simp_all
  · rfl

theorem history (s : Ledger) (cs : List Call) (good : s.spent.Nodup) :
    (outputs s cs).Nodup ∧ ∀ b ∈ outputs s cs, b ∉ s.spent := by
  induction cs generalizing s with
  | nil => simp [outputs]
  | cons c cs ih =>
    rw [outputs]
    by_cases d : c.durable = true
    · by_cases a : permits s c.request = true
      · by_cases k : c.request.kind = 2
        · have both := publish_unique s c.request k a
          have eq : (advance s c).spent = blocks c.request ++ s.spent := by
            simp [advance,d,(committed s c.request k a).2]
          obtain ⟨tail,dis⟩ := ih (advance s c) (eq.symm ▸ both)
          rw [eq] at dis
          simp only [List.mem_append,not_or] at dis
          have hb := List.nodup_append.mp both
          by_cases e : c.response = true
          · simp only [returned,d,e,a,k,beq_self_eq_true,Bool.and_self,ite_true]
            refine ⟨List.nodup_append.mpr ⟨hb.1,tail,?_⟩,?_⟩
            · intro x hx y hy same
              exact (dis y hy).1 (same ▸ hx)
            · intro b h
              rcases List.mem_append.mp h with u|v
              · exact fun w => hb.2.2 b u b w rfl
              · exact (dis b v).2
          · simp only [returned, Bool.eq_false_iff.mpr e, Bool.and_false, Bool.false_and,
              Bool.false_eq_true,ite_false,List.nil_append]
            exact ⟨tail,fun b h => (dis b h).2⟩
        · have g : (advance s c).spent = s.spent := by simp [advance,d,unchanged s _ k]
          simpa [returned,k,g] using ih (advance s c) (g.symm ▸ good)
      · simpa [returned,a,advance,commit] using ih s good
    · simpa [returned,advance,d] using ih s good

theorem no_repeat (cs : List Call) : (outputs initial cs).Nodup :=
  (history initial cs (by simp [initial])).1

/-- Insert one primary key at a time. None rolls the entire batch back.
The physical order of row insertions is immaterial to uniqueness. -/
def insertAll (old : List Block) : List Block → Option (List Block)
  | [] => some old
  | x :: xs => do
    let tail ← insertAll old xs
    if x ∈ tail then none else some (x :: tail)

theorem insert_exact (old xs : List Block) (ho : old.Nodup) :
    insertAll old xs =
      if (xs ++ old).Nodup then some (xs ++ old) else none := by
  induction xs with
  | nil => simp [insertAll,ho]
  | cons x xs ih =>
    rw [insertAll,ih,List.cons_append]
    by_cases h : (xs ++ old).Nodup
    · by_cases m : x ∈ xs ++ old <;> simp [h,m] <;> simp_all
    · simp [h]

theorem no_second_spend (s : Ledger) (r : Request) (pub : r.kind = 2)
    (used : Block) (old : used ∈ s.spent) (again : used ∈ blocks r) :
    permits s r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (List.nodup_append.mp (publish_unique s r pub ok)).2.2 used again used old rfl

/-- Transaction semantics, assuming a single existing pair. Test in the
order of the site function. The batch insert is provisional until success. -/
def transaction (s : Ledger) (r : Request) : Option Ledger := do
  if r.kind = 3 then return {s with site := {s.site with revoked := true}}
  guard (r.kind ≤ 2)
  guard (s.stamp ∈ r.expected)
  guard (accepts s.site r.owner r.point (r.kind == 1))
  if r.kind = 1 then
    guard (r.owner ≠ 0)
    return {s with site := {s.site with owner := r.owner}}
  if r.kind = 2 then
    guard (r.successor ≠ 0)
    guard (r.successor ≠ s.stamp)
    let rows ← insertAll s.spent (blocks r)
    return ⟨{s.site with point := r.point}, r.successor, rows⟩
  return s

theorem transaction_exact (s : Ledger) (r : Request) (good : s.spent.Nodup) :
    transaction s r = if permits s r then some (written s r) else none := by
  by_cases retire : r.kind = 3
  · simp [transaction,permits,written,update,retire]
  by_cases known : r.kind ≤ 2
  · by_cases current : s.stamp ∈ r.expected
    · by_cases pass : accepts s.site r.owner r.point (r.kind == 1) = true
      · have kinds : r.kind = 0 ∨ r.kind = 1 ∨ r.kind = 2 := by omega
        rcases kinds with h|h|h
        · simp [transaction,permits,written,h,current] at pass ⊢
          simp [pass,guard]
        · simp [h] at pass
          by_cases present : r.owner = 0 <;>
            simp [transaction,permits,written,update,h,current,pass,present,guard]
        · simp [h] at pass
          by_cases a : r.successor = 0
          · simp [transaction,permits,h,current,pass,a,guard]
          by_cases b : r.successor = s.stamp
          · simp [transaction,permits,h,current,pass,b,guard]
          by_cases c : (blocks r ++ s.spent).Nodup <;>
            simp [transaction,permits,written,update,h,current,pass,a,b,guard,insert_exact _ _ good,c]
      · simp [transaction,permits,retire,known,current,pass,guard]
    · simp [transaction,permits,retire,known,current,guard]
  · simp [transaction,permits,retire,known,guard]

def transactionTrace (s : Ledger) : List Call → List Block
  | [] => []
  | c :: cs =>
    if c.durable then
      match transaction s c.request with
      | none => transactionTrace s cs
      | some t =>
          (if c.response && c.request.kind == 2 then blocks c.request else []) ++
            transactionTrace t cs
    else transactionTrace s cs

theorem preserve (s : Ledger) (r : Request) (good : s.spent.Nodup) :
    (commit s r).spent.Nodup := by
  by_cases k : r.kind = 2
  · by_cases p : permits s r = true
    · rw [(committed s r k p).2]
      exact publish_unique s r k p
    · simpa [commit,p] using good
  · rwa [unchanged s r k]

theorem trace_exact (s : Ledger) (cs : List Call) (good : s.spent.Nodup) :
    transactionTrace s cs = outputs s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have next := ih (commit s c.request) (preserve s c.request good)
    rw [transactionTrace,outputs,transaction_exact _ _ good]
    by_cases d : c.durable = true
    · by_cases p : permits s c.request = true
      · simp [commit,p] at next
        simp [d,p,advance,commit,returned,next]
      · simp [d,p,advance,commit,returned,ih s good]
    · simp [d,advance,returned,ih s good]

theorem transaction_no_repeat (cs : List Call) :
    (transactionTrace initial cs).Nodup := by
  rw [trace_exact initial cs (by simp [initial])]
  exact no_repeat cs

/-- A local stop takes effect before either durable write. -/
structure Retirement where
  disabled : Bool
  policy : Bool
  registry : Bool

def stop (p : Retirement) (localOK siteOK : Bool) : Retirement :=
  ⟨true,p.policy || localOK,p.registry || siteOK⟩

theorem stopped (p : Retirement) (l g : Bool) :
    (stop p l g).disabled = true ∧
    (l = true → (stop p l g).policy = true) ∧
    (g = true → (stop p l g).registry = true) := by cases l <;> cases g <;> simp [stop]

example : permits initial ⟨2,0,⟨0,1,1,1⟩,[1],2,[12,12]⟩ = false := by decide
example : permits initial ⟨2,0,⟨0,1,1,1⟩,[1],2,[12,13]⟩ = true := by decide

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Commit
