import BCRun.Bytes

set_option autoImplicit false

/-!
The relation between a run of the bytecode and the translated controller.

`Runs q t w u r w' u'`: the translated program `t`, started in `w` with the random bytes and tokens `u`,
can end with `r`, `w'`, `u'`: there are decisions `p` (faults) and `c` (open conditions) that it uses up on
the way, whatever follows them. The decisions are chosen for the run of the bytecode at hand:

* the bytecode takes one decision for every disk operation, the translation one for every leaf, so
  several operations may stand for one leaf and the other way round;
* where the translation says `mayRefuse` for a check that Python really makes, the decision is
  `refuse` if the check fails;
* where it says `choice` for the change count of SQLite, the decision is the answer of the count.

`q` is the condition of an undisturbed run. Under `q` all decisions of the translation are
`none` and `false`, so its run is the run without faults (`Runs.quiet`). A failure of the surroundings
and a failed check contradict `q`: the lemmas ask for `¬q` there.

`Ends q txns t w u K E out`: the result `out` of the bytecode is matched by `t`: a value by a value (`K`), an
exception by `raised` (`E`), a lost process by `died`, after which the files of both are equal once
the open transactions `txns` are rolled back. In the first two cases the process is live, so no
`wrong` is hidden: a run without a meaning satisfies `Ends` for no `t`.
-/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto access look find mayRefuse durable replace memory attr setAttr
    self? setSelf coin token choice transaction cleanup attempt each mapEach need raise connection)

abbrev HM := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.M
abbrev HRes := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Res

/-- Random bytes and tokens that are still there. -/
abbrev Supply := List Bytes × List Nat
def supply (e : HEnv) : Supply := (e.coins, e.tokens)

/-- No failure is planned. -/
def Quiet (e : HEnv) : Prop := ∀ f ∈ e.faults, f = Fault.none

/-- The same files. -/
structure Files (a w : World) : Prop where
  store : w.store = a.store
  anchor : w.anchor = a.anchor
  staged : w.staged = a.staged
  stagedAnchor : w.stagedAnchor = a.stagedAnchor
  policy : w.policy = a.policy
  site : w.site = a.site

theorem Files.refl (w : World) : Files w w := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def Runs {α : Type} (q : Prop) (t : HM α) (w : World) (u : Supply) (r : HRes α) (w' : World) (u' : Supply) :
    Prop :=
  ∃ (p : List Fault) (c : List Bool),
    (∀ fs cs, t ⟨p ++ fs, u.1, u.2, c ++ cs⟩ w = (r, ⟨fs, u'.1, u'.2, cs⟩, w')) ∧
      (q → (∀ f ∈ p, f = Fault.none) ∧ ∀ b ∈ c, b = false)

namespace Runs
variable {α β : Type} {q : Prop} {t : HM α} {g : α → HM β} {w w1 w2 : World} {u u1 u2 : Supply}

protected theorem pure (a : α) : Runs q (Pure.pure a : HM α) w u (.ok a) w u :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩

protected theorem raise : Runs q (raise : HM α) w u .raised w u :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩

protected theorem bind {a : α} {r : HRes β} (h : Runs q t w u (.ok a) w1 u1) (k : Runs q (g a) w1 u1 r w2 u2) :
    Runs q (t >>= g) w u r w2 u2 := by
  obtain ⟨p, c, h, hq⟩ := h
  obtain ⟨p', c', k, kq⟩ := k
  refine ⟨p ++ p', c ++ c', fun fs cs => ?_, fun x => ⟨?_, ?_⟩⟩
  · simp only [Bind.bind, List.append_assoc, h, k]
  · intro f hf; rcases List.mem_append.mp hf with hf | hf
    · exact (hq x).1 f hf
    · exact (kq x).1 f hf
  · intro f hf; rcases List.mem_append.mp hf with hf | hf
    · exact (hq x).2 f hf
    · exact (kq x).2 f hf

theorem bind_raised (h : Runs q t w u .raised w1 u1) : Runs q (t >>= g) w u .raised w1 u1 := by
  obtain ⟨p, c, h, hq⟩ := h
  exact ⟨p, c, fun fs cs => by simp only [Bind.bind, h], hq⟩

theorem bind_died (h : Runs q t w u .died w1 u1) : Runs q (t >>= g) w u .died w1 u1 := by
  obtain ⟨p, c, h, hq⟩ := h
  exact ⟨p, c, fun fs cs => by simp only [Bind.bind, h], hq⟩

/-- With the same condition for a weaker one. -/
theorem mono {q' : Prop} {r : HRes α} (h : Runs q t w u r w1 u1) (i : q' → q) : Runs q' t w u r w1 u1 := by
  obtain ⟨p, c, h, k⟩ := h
  exact ⟨p, c, h, fun x => k (i x)⟩

/-! ### One storage operation of the translation -/

variable {f : World → Option (α × World)}

theorem done {a : α} (h : f w = some (a, w1)) : Runs q (access f) w u (.ok a) w1 u :=
  ⟨[Fault.none], [], fun fs cs => by simp [access, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, h], fun _ => ⟨by simp, by simp⟩⟩

/-- A missing row or a violated constraint. -/
theorem fails (h : f w = none) : Runs q (access f) w u .raised w u :=
  ⟨[Fault.none], [], fun fs cs => by simp [access, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, h], fun _ => ⟨by simp, by simp⟩⟩

theorem refused (hq : ¬q) : Runs q (access f) w u .raised w u :=
  ⟨[Fault.refuse], [], fun fs cs => by simp [access, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩

theorem lost (hq : ¬q) : Runs q (access f) w u .died w u :=
  ⟨[Fault.die], [], fun fs cs => by simp [access, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩

protected theorem memory {f : World → α × World} : Runs q (memory f) w u (.ok (f w).1) (f w).2 u :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩

protected theorem attr {f : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Handle → α} {r : Ref} : Runs q (attr r f) w u (.ok (f (w.handle r))) w u := Runs.memory

protected theorem self? {f : Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Control → α} : Runs q (self? f) w u (.ok (f w.ctl)) w u := Runs.memory

/-! ### Files outside a transaction -/

variable {k : World → World}

protected theorem durable : Runs q (durable k) w u (.ok ()) (k w) u :=
  ⟨[Fault.none], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.durable, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun _ => ⟨by simp, by simp⟩⟩
theorem durable_refused (hq : ¬q) : Runs q (durable k) w u .raised w u :=
  ⟨[Fault.refuse], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.durable, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem durable_late (hq : ¬q) : Runs q (durable k) w u .raised (k w) u :=
  ⟨[Fault.late], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.durable, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem durable_lost (hq : ¬q) : Runs q (durable k) w u .died w u :=
  ⟨[Fault.die], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.durable, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem durable_lostLate (hq : ¬q) : Runs q (durable k) w u .died (k w) u :=
  ⟨[Fault.dieLate], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.durable, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩

protected theorem replace : Runs q (replace k) w u (.ok ()) (k w) u :=
  ⟨[Fault.none], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.replace, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun _ => ⟨by simp, by simp⟩⟩
theorem replace_refused (hq : ¬q) : Runs q (replace k) w u .raised w u :=
  ⟨[Fault.refuse], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.replace, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem replace_lost (hq : ¬q) : Runs q (replace k) w u .died w u :=
  ⟨[Fault.die], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.replace, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem replace_lostLate (hq : ¬q) : Runs q (replace k) w u .died (k w).lost u :=
  ⟨[Fault.dieLate], [], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.replace, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩

/-! ### Random values and open conditions -/

protected theorem coin {c : Bytes} {cs : List Bytes} {ts : List Nat} :
    Runs q coin w (c :: cs, ts) (.ok c) w (cs, ts) :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
theorem no_coin {ts : List Nat} : Runs q coin w ([], ts) .raised w ([], ts) :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
protected theorem token {n : Nat} {cs : List Bytes} {ts : List Nat} :
    Runs q token w (cs, n :: ts) (.ok (n + 1)) w (cs, ts) :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
theorem no_token {cs : List Bytes} : Runs q token w (cs, []) .raised w (cs, []) :=
  ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
protected theorem choice (b : Bool) (hq : q → b = false) : Runs q choice w u (.ok b) w u :=
  ⟨[], [b], fun fs cs => by simp [Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.choice], fun x => ⟨by simp, by simp [hq x]⟩⟩

/-! ### Transactions and handlers -/

section
variable {p : Part} {b : HM α} {a : α}

theorem commit (h : Runs q b w u (.ok a) w1 u1) : Runs q (transaction p b) w u (.ok a) w1 u1 := by
  obtain ⟨x, c, h, k⟩ := h
  refine ⟨Fault.none :: x ++ [Fault.none], c, fun fs cs => ?_, fun y => ⟨?_, (k y).2⟩⟩
  · have := h (Fault.none :: fs) cs
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    simp [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, this]
  · intro f hf
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | hf | rfl
    · rfl
    · exact (k y).1 f hf
    · rfl

/-- The end of a transaction whose body has completed. -/
theorem commit_with (h : Runs q b w u (.ok a) w1 u1) (hq : ¬q) :
    Runs q (transaction p b) w u .raised (p.restore w w1) u1 ∧ Runs q (transaction p b) w u .raised w1 u1 ∧
    Runs q (transaction p b) w u .died (p.restore w w1) u1 ∧ Runs q (transaction p b) w u .died w1 u1 := by
  obtain ⟨x, c, h, k⟩ := h
  have go : ∀ (z : Fault) (r : HRes α) (v : World),
      (∀ fs cs, transaction p b ⟨Fault.none :: x ++ z :: fs, u.1, u.2, c ++ cs⟩ w = (r, ⟨fs, u1.1, u1.2, cs⟩, v)) →
      Runs q (transaction p b) w u r v u1 := fun z r v e =>
    ⟨Fault.none :: x ++ [z], c, fun fs cs => by simpa using e fs cs, fun y => absurd y hq⟩
  refine ⟨go .refuse _ _ ?_, go .late _ _ ?_, go .die _ _ ?_, go .dieLate _ _ ?_⟩ <;>
    · intro fs cs
      simp only [List.cons_append]
      simp only [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, List.headD_cons,
        List.tail_cons, h]

theorem rollback (h : Runs q b w u .raised w1 u1) :
    Runs q (transaction p b) w u .raised (p.restore w w1) u1 := by
  obtain ⟨x, c, h, k⟩ := h
  refine ⟨Fault.none :: x, c, fun fs cs => ?_, fun y => ⟨?_, (k y).2⟩⟩
  · simp [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, h]
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact (k y).1 f hf

theorem lost_inside (h : Runs q b w u .died w1 u1) :
    Runs q (transaction p b) w u .died (p.restore w w1) u1 := by
  obtain ⟨x, c, h, k⟩ := h
  refine ⟨Fault.none :: x, c, fun fs cs => ?_, fun y => ⟨?_, (k y).2⟩⟩
  · simp [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault, h]
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact (k y).1 f hf

theorem begin_refused (hq : ¬q) : Runs q (transaction p b) w u .raised w u :=
  ⟨[Fault.refuse], [], fun fs cs => by simp [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩
theorem begin_lost (hq : ¬q) : Runs q (transaction p b) w u .died w u :=
  ⟨[Fault.die], [], fun fs cs => by simp [transaction, Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env.fault], fun x => absurd x hq⟩

variable {z : HM Unit}

theorem attempt_ok {b : HM Unit} {x : Unit} (h : Runs q b w u (.ok x) w1 u1) : Runs q (attempt b) w u (.ok true) w1 u1 := by
  obtain ⟨p, c, h, k⟩ := h
  exact ⟨p, c, fun fs cs => by simp only [attempt, h], k⟩
theorem attempt_raised {b : HM Unit} (h : Runs q b w u .raised w1 u1) : Runs q (attempt b) w u (.ok false) w1 u1 := by
  obtain ⟨p, c, h, k⟩ := h
  exact ⟨p, c, fun fs cs => by simp only [attempt, h], k⟩
theorem attempt_died {b : HM Unit} (h : Runs q b w u .died w1 u1) : Runs q (attempt b) w u .died w1 u1 := by
  obtain ⟨p, c, h, k⟩ := h
  exact ⟨p, c, fun fs cs => by simp only [attempt, h], k⟩
/-- The body has raised: the handler runs and the exception goes on. -/
theorem cleanup_then {r : HRes α} (h : Runs q b w u .raised w1 u1)
    (k : Runs q (z >>= fun _ => (raise : HM α)) w1 u1 r w2 u2) : Runs q (cleanup b z) w u r w2 u2 := by
  obtain ⟨p, c, h, kq⟩ := h
  obtain ⟨p', c', h', kq'⟩ := k
  refine ⟨p ++ p', c ++ c', fun fs cs => ?_, fun y => ⟨?_, ?_⟩⟩
  · have := h' fs cs
    simp only [cleanup, List.append_assoc, h]
    rw [← this]
    simp only [Bind.bind, raise]
    generalize z _ _ = o
    rcases o with ⟨_ | _ | _, _, _⟩ <;> rfl
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (kq y).1 f hf
    · exact (kq' y).1 f hf
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (kq y).2 f hf
    · exact (kq' y).2 f hf
theorem cleanup_ok (h : Runs q b w u (.ok a) w1 u1) : Runs q (cleanup b z) w u (.ok a) w1 u1 := by
  obtain ⟨x, c, h, k⟩ := h
  exact ⟨x, c, fun fs cs => by simp only [cleanup, h], k⟩
theorem cleanup_died (h : Runs q b w u .died w1 u1) : Runs q (cleanup b z) w u .died w1 u1 := by
  obtain ⟨x, c, h, k⟩ := h
  exact ⟨x, c, fun fs cs => by simp only [cleanup, h], k⟩
/-- The handler runs, and the exception goes on whether the handler completes or raises. -/
theorem cleanup_raised {r : HRes Unit} (h : Runs q b w u .raised w1 u1) (k : Runs q z w1 u1 r w2 u2) :
    Runs q (cleanup b z) w u (match r with | .died => .died | _ => .raised) w2 u2 := by
  obtain ⟨x, c, h, hq⟩ := h
  obtain ⟨x', c', k, kq⟩ := k
  refine ⟨x ++ x', c ++ c', fun fs cs => ?_, fun y => ⟨?_, ?_⟩⟩
  · simp only [cleanup, List.append_assoc, h, k]
    cases r <;> rfl
  · intro f hf; rcases List.mem_append.mp hf with hf | hf
    · exact (hq y).1 f hf
    · exact (kq y).1 f hf
  · intro f hf; rcases List.mem_append.mp hf with hf | hf
    · exact (hq y).2 f hf
    · exact (kq y).2 f hf
end

/-! ### Loops -/

theorem each_nil {σ : Type} {f : σ → α → HM σ} {s : σ} : Runs q (each f s []) w u (.ok s) w u := Runs.pure s
theorem each_cons {σ : Type} {f : σ → α → HM σ} {s s1 : σ} {x : α} {xs : List α} {r : HRes σ}
    (h : Runs q (f s x) w u (.ok s1) w1 u1) (k : Runs q (each f s1 xs) w1 u1 r w2 u2) :
    Runs q (each f s (x :: xs)) w u r w2 u2 := Runs.bind h k

end Runs

/-! ### Results -/


/-- An exception that `except Exception` catches; the program raises no other. -/
def IsExc (v : V) : Prop := ∃ c args, v = .obj (.exc c args) ∧ c.under .Exception = true

/-- The files after every open transaction is rolled back. -/
def undone (txns : List (Nat × Part × World)) (w : World) : World :=
  txns.foldl (fun w t => t.2.1.restore t.2.2 w) w

def Ends {α B : Type} (q : Prop) (txns : List (Nat × Part × World)) (t : HM α) (w : World) (u : Supply)
    (K : α → B → St → World → Prop) (E : St → World → Prop) : Except V B × St → Prop
  | (.ok b, s) => s.mode = .live ∧ (q → Quiet s.env) ∧
      ∃ x w', Runs q t w u (.ok x) w' (supply s.env) ∧ K x b s w'
  | (.error v, s) =>
      (s.mode = .live ∧ (q → Quiet s.env) ∧ IsExc v ∧ ∃ w', Runs q t w u .raised w' (supply s.env) ∧ E s w') ∨
      (s.mode = .dead ∧ ∃ w', Runs q t w u .died w' (supply s.env) ∧ Files s.world (undone txns w'))

/-- Evaluate as far as the hypotheses decide it. The arguments are facts about the present state. -/
syntax "ev" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ev $[$l]?) => `(tactic| simp only [bc] $[$l]?)
  | `(tactic| ev [$xs,*] $[$l]?) => `(tactic| simp only [bc, $xs,*] $[$l]?)

/-- Evaluate as far as the context decides it. -/
macro "go" : tactic => `(tactic| simp only [bc, *])

/-- An evaluation has a result with the property `P`. -/
def Done {R : Type} (P : R → Prop) (r : Option R) : Prop := ∃ x, r = some x ∧ P x

@[bc] theorem done_some {R : Type} (P : R → Prop) (x : R) : Done P (some x) = P x := by
  unfold Done; simp

theorem Done.ite {R : Type} {P : R → Prop} {c : Prop} [Decidable c] {a b : Option R}
    (ha : c → Done P a) (hb : ¬c → Done P b) : Done P (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

@[bc] theorem wrap_go (b : Bool) (o : Op → List V → Option V → St → Res St) (L : PyBC.Env Obj) (s : St) :
    wrap b o (some (.ok .go, L, s)) = some (.ok (.lit .none), s) := rfl
@[bc] theorem wrap_ret (b : Bool) (o : Op → List V → Option V → St → Res St) (L : PyBC.Env Obj) (s : St) (v : V) :
    wrap b o (some (.ok (.ret v), L, s)) = some (.ok v, s) := rfl
@[bc] theorem wrap_exc (o : Op → List V → Option V → St → Res St) (L : PyBC.Env Obj) (s : St) (v : V) :
    wrap false o (some (.error v, L, s)) = some (.error v, s) := rfl

/-- An exception that leaves a generator passes `stopIter`. -/
@[bc] theorem wrap_exc_gen (o : Op → List V → Option V → St → Res St) (L : PyBC.Env Obj) (s : St) (v : V) :
    wrap true o (some (.error v, L, s)) = some (raised (o .stopIter [v] none s)) := by
  unfold wrap raised
  dsimp only
  rw [ite_eq_left rfl]
  rcases o .stopIter [v] none s with ⟨_ | _, _⟩ <;> rfl

/-- **The rule for a captured function.** Evaluate its source tree with the primitives; whatever
holds for the result of the evaluation holds for the run of the code object. -/
theorem of_tree {src : Src} {cx : Around} {c : Code} (same : SameRuns src cx c) {P : Res St → Prop}
    (C : Crypto) (d : Nat) (f : Fn) (i : Option Nat) (hc : codeOf f i = some c) (y : Yield)
    (args cells : List V) (s : St) (sc : Scope) (xs : List Name) (yld : Bool) (n : Nat)
    (ha : args.length = src.params.length) (hl : cells.length = (src.closure cx.outer).length)
    (hs : src.scope cx = sc) (hn : sc.cell = []) (hy : src.info.yld = yld)
    (hx : src.params ++ src.closure cx.outer = xs)
    (h : Done P (wrap yld (prims C (call C d) f y).opc
      (src.eval (prims C (call C d) f y) n sc (bindAll xs (args ++ cells)) s))) :
    P (call C (d + 1) f i y args cells s) := by
  subst hy hx
  obtain ⟨⟨r, t⟩, h, hp⟩ := h
  obtain ⟨o, h1, h2⟩ := run_wrap _ src cx args cells s n sc hs hn _ rfl r t h
  rw [call_src same C d f i hc y args cells s ha hl h1, h2]
  exact hp

/-- Evaluate and split on every open condition, up to the next disk operation or the result. -/
macro "conds" : tactic => `(tactic| repeat' (first | refine Done.ite (fun _ => ?_) (fun _ => ?_) | go))

end BCRun
