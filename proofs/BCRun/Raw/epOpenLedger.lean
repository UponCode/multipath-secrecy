import BCRun.Raw.epOpenRead

set_option autoImplicit false

/-! The tests of the ledger in `Endpoint.__init__`, for a store of mode 4, and the attributes from `strict` to `loaded`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Store Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem opt_depth (x : Store) : dictFind (.lit (.str n!"depth")) (optPairs x) = some (some (nat x.dev.depth)) := by simp only [optPairs, bc]
theorem opt_floor (x : Store) : dictFind (.lit (.str n!"last_accepted")) (optPairs x) = some (some (nat x.dev.floor)) := by
  simp only [optPairs, bc]
theorem opt_starts (x : Store) : dictFind (.lit (.str n!"starts")) (optPairs x) = some (some (nat x.dev.starts)) := by
  simp only [optPairs, bc]


section
variable {α : Type} {q : Prop} {C : Crypto} {d m n : Nat} {y : Yield} {r : Ref} {i c j low : Nat} {s0 : St} {z : Store}
  {t : HM α} {w : World}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

set_option hygiene false in
/-- A test fails, and `f` shows that it cannot fail in an undisturbed run. -/
macro "lose" f:term : tactic => `(tactic| exact Reading.fail (rd.vars (by rfl) (by rfl)) ref err $f rfl (isExc _ _))

set_option hygiene false in
/-- From the test of the depth against the label to the end of the ledger tests. -/
macro "ledger_end" : tactic => `(tactic| (
    by_cases d1 : z.dev.depth < z.dev.label
    rotate_left
    · ev [h, eo, oc, b0, bo, hm, d1, opt_depth, nameBeq, Nat.zero_le]
      lose fun x => d1 (fits x).allotted.after
    ev [h, eo, oc, b0, bo, hm, d1, opt_depth, nameBeq, Nat.zero_le]
    by_cases d2 : ((18446744073709551616 : Nat) : Int) < ((z.dev.label + z.dev.sessionCap : Nat) : Int) - (z.dev.depth : Int)
    · ev [h, d2]
      lose fun x => by have := (fits x).allotted.range; omega
    ev [h, eo, oc, b0, bo, hm, d2, opt_starts, nameBeq, Nat.zero_le]
    by_cases d3 : 4 ≤ z.dev.startCap
    rotate_left
    · ev [h, d3]
      lose fun x => d3 (fits x).allotted.least
    by_cases d4 : z.dev.startCap < 9223372036854775808
    rotate_left
    · ev [h, d3, d4]
      lose fun x => d4 (fits x).allotted.started
    ev [h, eo, oc, b0, bo, hm, d3, d4, opt_starts, nameBeq, Nat.zero_le]
    by_cases d5 : z.dev.starts ≤ z.dev.startCap
    rotate_left
    · ev [h, d5]
      lose fun x => d5 (fits x).starts
    ev [h, eo, oc, b0, bo, hm, d5, nameBeq, Nat.zero_le]
    exact next _ _ (rd.vars (by rfl) (by rfl)) hp (by first | rfl | (rw [c2]; rfl)) ho))

/-- The four tests of the ledger. -/
theorem epOpen_run3 (sp : Spots i c j s0) (ref : Refusable q t w (supply s0.env)) (fits : q → Loads z)
    (err : OnFail q r i c j n low s0 w E)
    (next : ∀ L s, Reading q r i c j n low s0 (openFs2 r c j z) L s → L n!"profile" = some (.obj .pilot6) →
      L n!"pending" = some (nat z.dev.outstanding) → Opts z s0 L s →
      Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t4 none L s))
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs2 r c j z) L s) (hp : L n!"profile" = some (.obj .pilot6))
    (hm : L n!"mode" = some (nat 4)) (ho : Opts z s0 L s) :
    Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t3 none L s) := by
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨h, hq, u, g, hw, eo, ec, ep, b0, _⟩ := id rd
  obtain ⟨o, bo, lo, _, oc⟩ := id ho
  unfold epOpen_t3
  ev [h, eo, oc, b0, bo, hm, opt_depth, opt_floor, opt_starts, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq, Nat.zero_le]
  by_cases a1 : z.dev.depth < z.dev.sessionCap
  rotate_left
  · ev [h, a1]
    exact rd.fail ref err (fun x => a1 (fits x).allotted.room) rfl (isExc _ _)
  by_cases a2 : z.dev.sessionCap < 9223372036854775808
  rotate_left
  · ev [h, a1, a2]
    exact rd.fail ref err (fun x => a2 (fits x).allotted.capped) rfl (isExc _ _)
  ev [h, eo, oc, b0, bo, hm, a1, a2, opt_floor, nameBeq, Nat.zero_le]
  by_cases a3 : z.dev.floor < 2147483648
  rotate_left
  · ev [h, a3]
    exact rd.fail ref err (fun x => a3 (fits x).floor) rfl (isExc _ _)
  ev [h, eo, oc, b0, bo, hm, a3, optPairs_phase, optPairs_outstanding, nameBeq, Nat.zero_le]
  by_cases b1 : (decide (z.dev.phase = 0) || (decide (z.dev.phase = 1) || decide (z.dev.phase = 2))) = true
  rotate_left
  · ev [h, b1]
    refine Reading.fail (rd.vars (by rfl) (by rfl)) ref err (fun x => b1 ?_) rfl (isExc _ _)
    have := (fits x).phase.1
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have two : z.dev.phase = 0 ∨ z.dev.phase = 1 ∨ z.dev.phase = 2 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at b1; exact b1
  clear b1
  by_cases ha : z.role = .alice
  · by_cases c1 : z.dev.phase = 0
    rotate_left
    · rcases two with x | x | x
      · exact absurd x c1
      all_goals
        ev [h, eo, oc, b0, bo, hm, ha, x, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => c1 ((fits x).phase.2.1 ha)
    by_cases c2 : z.dev.outstanding = 0
    · ev [h, eo, oc, b0, bo, hm, ha, c1, c2, opt_depth, nameBeq, Nat.zero_le]
      ledger_end
    · by_cases c3 : 8 ≤ z.dev.outstanding
      rotate_left
      · ev [h, eo, oc, b0, bo, hm, ha, c1, c2, c3, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => (fits x).outstanding.elim c2 fun x => c3 x.2.1
      by_cases c4 : z.dev.outstanding < 2147483648
      rotate_left
      · ev [h, eo, oc, b0, bo, hm, ha, c1, c2, c3, c4, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => (fits x).outstanding.elim c2 fun x => c4 x.2.2
      ev [h, eo, oc, b0, bo, hm, ha, c1, c2, c3, c4, opt_depth, nameBeq, Nat.zero_le]
      ledger_end
  · by_cases c1 : z.dev.phase = 2 ∧ z.dev.depth = 0
    · obtain ⟨c1, c2⟩ := c1
      ev [h, eo, oc, b0, bo, hm, ha, c1, c2, opt_depth, nameBeq, Nat.zero_le]
      lose fun x => (fits x).phase.2.2 c1 c2
    by_cases c2 : z.dev.outstanding = 0
    rotate_left
    · rcases two with x | x | x
      · ev [h, eo, oc, b0, bo, hm, ha, x, c2, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => (fits x).outstanding.elim c2 fun x => ha x.1
      · ev [h, eo, oc, b0, bo, hm, ha, x, c2, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => (fits x).outstanding.elim c2 fun x => ha x.1
      · have c3 : z.dev.depth ≠ 0 := fun y => c1 ⟨x, y⟩
        ev [h, eo, oc, b0, bo, hm, ha, x, c2, c3, opt_depth, nameBeq, Nat.zero_le]
        lose fun x => (fits x).outstanding.elim c2 fun x => ha x.1
    rcases two with x | x | x
    · ev [h, eo, oc, b0, bo, hm, ha, x, c2, opt_depth, nameBeq, Nat.zero_le]
      ledger_end
    · ev [h, eo, oc, b0, bo, hm, ha, x, c2, opt_depth, nameBeq, Nat.zero_le]
      ledger_end
    · have c3 : z.dev.depth ≠ 0 := fun y => c1 ⟨x, y⟩
      ev [h, eo, oc, b0, bo, hm, ha, x, c2, c3, opt_depth, nameBeq, Nat.zero_le]
      ledger_end
end
end BCRun
