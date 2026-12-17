import StreamCommit

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Returns
open Commit

/-!
The registered release boundary for one immutable reservation. A decoded ID
is (public label, block name, slot). The body of Controller.release is
translated from its Python AST at build time. The primitive calls have
contracts: the two local calls supply their actual results or interrupt,
a failed check never resumes, and publication is a serial site transaction.
The projection omits private data and local side effects. Administrative
writes (including retirement on failure) are separate site events.
-/

abbrev KeyId := Nat × Nat × Nat

def slots (base width : Nat) (x : Commit.Block) : List KeyId :=
  (List.range width).map fun j => (base + x.1, x.2, j)

def ids (base width : Nat) (xs : List Commit.Block) := xs.flatMap (slots base width)

theorem ids_unique (base width : Nat) (xs : List Commit.Block) (h : xs.Nodup) :
    (ids base width xs).Nodup := by
  unfold ids List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    unfold slots
    rw [List.pairwise_map]
    apply (List.nodup_range (n := width)).imp
    intro i j ne same
    exact ne (congrArg (fun p : KeyId => p.2.2) same)
  · apply h.imp
    intro b c ne k hk l hl same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp only [Prod.mk.injEq,Nat.add_left_cancel_iff] at same
    exact ne (Prod.ext same.1 same.2.1)

theorem size (base width : Nat) (xs : List Commit.Block) :
    (ids base width xs).length = xs.length * width := by
  induction xs with
  | nil => simp [ids]
  | cons b xs ih =>
    change (slots base width b ++ ids base width xs).length = _
    rw [List.length_append,ih]
    simp [slots,Nat.add_mul,Nat.add_comm]

structure Batch where
  label : Nat
  epoch : Nat
  names : List Nat
  identifiers : List KeyId
  lengths : List Nat

structure Attempt where
  site : Request
  label : Nat
  names : List Nat
  authorized : Bool
  selected : Bool
  issued : Batch
  fetched : Batch
  issueCompleted : Bool
  fetchCompleted : Bool
  equalPayload : Bool
  durable : Bool
  response : Bool

def request (a : Attempt) : Request := { a.site with kind := 2, names := a.names }

def shape (a : Attempt) (b : Batch) : Bool :=
  b.label == a.label && b.epoch == a.site.point.epoch && b.names == a.names &&
  b.identifiers == ids 0 32 (a.names.map fun n => (a.label,n)) &&
  b.lengths == List.replicate (32 * a.names.length) 32

inductive Op where
  | authorize | select | issue | checkSender | fetch | checkReceiver
  | agree | publish | give

-- Parsed release
def program : List Op :=
  [.authorize, .select, .issue, .checkSender, .fetch, .checkReceiver, .agree, .publish, .give]
-- End parsed release

def test (a : Attempt) : Op → Bool
  | .authorize => a.authorized
  | .select => a.selected
  | .issue => a.issueCompleted
  | .checkSender => shape a a.issued
  | .fetch => a.fetchCompleted
  | .checkReceiver => shape a a.fetched
  | .agree => a.equalPayload
  | _ => false

def execute (base : Nat) (a : Attempt) (s : Ledger) : List Op → List KeyId
  | [] => []
  | .give :: _ => a.issued.identifiers
  | .publish :: rest =>
    if a.label == base + a.site.point.epoch && a.durable then
      match transaction s (request a) with
      | none => []
      | some _ => if a.response then execute base a s rest else []
    else []
  | op :: rest => if test a op then execute base a s rest else []

def ready (base : Nat) (a : Attempt) : Bool :=
  a.authorized && a.selected && a.issueCompleted && shape a a.issued &&
    a.fetchCompleted && shape a a.fetched && a.equalPayload &&
    a.label == base + a.site.point.epoch

def call (base : Nat) (a : Attempt) : Call :=
  ⟨request a,ready base a && a.durable,a.response⟩

theorem shape_ids (base : Nat) (a : Attempt) (b : Batch)
    (ok : shape a b = true) (lab : a.label = base + a.site.point.epoch) :
    b.identifiers = ids base 32 (Commit.blocks (request a)) := by
  simp only [shape,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1.2]
  simp [ids,Commit.blocks,request,slots,lab,List.flatMap_map]

private theorem distribute (p q : Prop) [Decidable p] [Decidable q] (x y : List KeyId) :
    (if p ∧ q then x else y) = (if p then if q then x else y else y) := by
  by_cases a : p <;> simp [a]

theorem execute_formula (base : Nat) (a : Attempt) (s : Ledger) :
    execute base a s program =
    if ready base a && a.durable then
      match transaction s (request a) with
      | none => []
      | some _ => if a.response then a.issued.identifiers else []
    else [] := by
  simp only [program,execute,test,ready,Bool.and_eq_true,distribute]

theorem exact_return (base : Nat) (a : Attempt) (s : Ledger) (good : s.spent.Nodup) :
    execute base a s program = ids base 32 (returned s (call base a)) := by
  rw [execute_formula,transaction_exact s _ good]
  by_cases h : ready base a = true
  · have parts := h
    simp only [ready,Bool.and_eq_true,beq_iff_eq] at parts
    have ident := shape_ids base a a.issued parts.1.1.1.1.2 parts.2
    by_cases p : permits s (request a) = true <;> cases d : a.durable <;>
      cases r : a.response <;> simp [h,p,d,r,call,returned,ident,ids,show (request a).kind = 2 from rfl]
  · simp [call,returned,h,ids]

inductive Entry where
  | release (a : Attempt)
  | other (r : Request) (durable : Bool)

def project (base : Nat) : Entry → Call
  | .release a => call base a
  | .other r d => ⟨r,d,false⟩

def result (base : Nat) (s : Ledger) : Entry → List KeyId
  | .release a => execute base a s program
  | .other _ _ => []

/-- State effect of the extracted statements, including a lost reply. -/
def after (base : Nat) (a : Attempt) (s : Ledger) : List Op → Ledger
  | [] => s
  | .give :: _ => s
  | .publish :: _ =>
    if a.label == base + a.site.point.epoch && a.durable then
      (transaction s (request a)).getD s
    else s
  | op :: rest => if test a op then after base a s rest else s

private theorem distributeState (p q : Prop) [Decidable p] [Decidable q] (x y : Ledger) :
    (if p ∧ q then x else y) = (if p then if q then x else y else y) := by
  by_cases a : p <;> simp [a]

theorem after_formula (base : Nat) (a : Attempt) (s : Ledger) :
    after base a s program =
      if ready base a && a.durable then (transaction s (request a)).getD s else s := by
  simp only [program,after,test,ready,Bool.and_eq_true,distributeState]

def post (base : Nat) (s : Ledger) : Entry → Ledger
  | .release a => after base a s program
  | .other r d => if d then (transaction s r).getD s else s

theorem post_exact (base : Nat) (s : Ledger) (e : Entry) (good : s.spent.Nodup) :
    post base s e = Commit.advance s (project base e) := by
  cases e with
  | release a =>
    rw [post,after_formula,transaction_exact _ _ good]
    by_cases p : permits s (request a) = true <;>
      simp [p,project,Commit.advance,call,commit]
  | other r d =>
    rw [post,transaction_exact _ _ good]
    by_cases p : permits s r = true <;> simp [p,project,Commit.advance,commit]

def trace (base : Nat) (s : Ledger) : List Entry → List KeyId
  | [] => []
  | x :: xs => result base s x ++ trace base (post base s x) xs

theorem trace_ids (base : Nat) (s : Ledger) (xs : List Entry) (good : s.spent.Nodup) :
    trace base s xs = ids base 32 (outputs s (xs.map (project base))) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have g : (Commit.advance s (project base x)).spent.Nodup := by
      unfold Commit.advance
      split
      · exact preserve _ _ good
      · exact good
    have one : result base s x = ids base 32 (returned s (project base x)) := by
      cases x with
      | release a => exact exact_return base a s good
      | other r d => simp [result,project,returned,ids]
    rw [trace,post_exact _ _ _ good,List.map_cons,outputs,one,ih _ g]
    simp [ids]

theorem no_repeated_slot (base : Nat) (xs : List Entry) :
    (trace base initial xs).Nodup := by
  rw [trace_ids base initial xs (by simp [initial])]
  exact ids_unique _ _ _ (no_repeat _)

theorem trace_length (base : Nat) (xs : List Entry) :
    (trace base initial xs).length = (outputs initial (xs.map (project base))).length * 32 := by
  rw [trace_ids base initial xs (by simp [initial]),size]

theorem occupied (base : Nat) (xs : List Entry) (id : KeyId)
    (h : id ∈ trace base initial xs) : base ≤ id.1 ∧ id.2.2 < 32 := by
  rw [trace_ids base initial xs (by simp [initial])] at h
  obtain ⟨b,_,k⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp k
  exact ⟨Nat.le_add_right _ _,List.mem_range.mp hi⟩

/-- The upper reservation bound is a separate site obligation. -/
theorem adjacent (low next : Nat) (xs ys : List Entry)
    (bounded : ∀ id ∈ trace low initial xs, id.1 < next) :
    (trace low initial xs ++ trace next initial ys).Nodup := by
  refine List.nodup_append.mpr ⟨no_repeated_slot _ _,no_repeated_slot _ _,?_⟩
  intro x hx y hy same
  subst y
  exact Nat.not_le_of_lt (bounded x hx) (occupied next ys x hy).1

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Returns
