import BCRun.Raw.epOpenLedger

set_option autoImplicit false

/-! `Endpoint.__init__`: the attributes from `strict` to `loaded`, and the two tests of `options["anchor"]`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Store Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem opt_strict (x : Store) : dictFind (.lit (.str n!"strict")) (optPairs x) = some (some (nat 1)) := by simp only [optPairs, bc]
theorem opt_status (x : Store) : dictFind (.lit (.str n!"status")) (optPairs x) = some (some (nat 0)) := by simp only [optPairs, bc]
theorem opt_closed (x : Store) : dictFind (.lit (.str n!"closed")) (optPairs x) = some (some (bit x.dev.closed)) := by simp only [optPairs, bc]
theorem opt_locked (x : Store) : dictFind (.lit (.str n!"locked")) (optPairs x) = some (some (bit x.dev.locked)) := by simp only [optPairs, bc]
theorem opt_abandoned (x : Store) : dictFind (.lit (.str n!"abandoned")) (optPairs x) = some (some (bit x.dev.abandoned)) := by
  simp only [optPairs, bc]
theorem opt_control (x : Store) : dictFind (.lit (.str n!"control")) (optPairs x) = some (some (nat 2)) := by simp only [optPairs, bc]
theorem opt_anchor (x : Store) : dictFind (.lit (.str n!"anchor")) (optPairs x) = some (some (nat 1)) := by simp only [optPairs, bc]
theorem opt_mark (x : Store) : dictFind (.lit (.str n!"mark")) (optPairs x) = some (some (nat x.mark)) := by simp only [optPairs, bc]

theorem truth_bit (s : St) (b : Bool) : truthV s (bit b) = some b := by cases b <;> simp only [bit, Bool.toNat, cond, bc]

/-- The number of blocks whose name no round gives. -/
def oddBlocks (z : Store) : Nat := ((keys z.dev.chunks).filter (2147483648 ≤ ·)).length

theorem oddBlocks_zero {z : Store} (h : Loads z) : oddBlocks z = 0 := by
  unfold oddBlocks keys
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have := h.names e he
  simp only [decide_eq_true_eq]; omega

/-- All attributes before the mark is known. -/
def openFs4 (r : Ref) (c j : Nat) (z : Store) : List (Name × V) :=
  openFs2 r c j z ++ [(n!"strict", boolV true), (n!"status", boolV false), (n!"closed", boolV z.dev.closed),
    (n!"locked", boolV z.dev.locked), (n!"abandoned", boolV z.dev.abandoned), (n!"control", nat 2),
    (n!"depth", nat z.dev.depth), (n!"loaded", nat (oddBlocks z))]

section
variable {α : Type} {q : Prop} {C : Crypto} {d m n : Nat} {y : Yield} {r : Ref} {i c j low : Nat} {s0 : St} {z : Store}
  {t : HM α} {w : World}
  {K : α → Flow Obj → PyBC.Env Obj → St → World → Prop} {E : PyBC.Env Obj → St → World → Prop}

/-- From `self.strict` to the tests of the anchor. -/
theorem epOpen_run4 (hf : Files s0.world w) (hx : w.store r = some z) (sp : Spots i c j s0) (ref : Refusable q t w (supply s0.env))
    (err : OnFail q r i c j n low s0 w E)
    (next : ∀ L s, Reading q r i c j n low s0 (openFs4 r c j z) L s → L n!"profile" = some (.obj .pilot6) →
      L n!"pending" = some (nat z.dev.outstanding) → Opts z s0 L s →
      Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t5 none L s))
    (L : PyBC.Env Obj) (s : St) (rd : Reading q r i c j n low s0 (openFs2 r c j z) L s) (hp : L n!"profile" = some (.obj .pilot6))
    (hn : L n!"pending" = some (nat z.dev.outstanding)) (ho : Opts z s0 L s) :
    Done (EndsL q s0.txns t w (supply s0.env) K E) (evalSs (prims C (call C (d + 3)) .Endpoint_open y) m epOpen_sc epOpen_t4 none L s) := by
  obtain ⟨li, lc, lj, ic, ij⟩ := id sp
  obtain ⟨h, hq, u, g, hw, eo, ec, ep, b0, _⟩ := id rd
  obtain ⟨o, bo, lo, ox, oc⟩ := id ho
  have fs : s.world.store r = some z := by rw [hw, ← hf.store]; exact hx
  have ic' := Ne.symm ic
  have io : o ≠ i := by omega
  unfold epOpen_t4
  ev [h, eo, ec, oc, b0, bo, opt_strict, opt_status, opt_closed, opt_locked, opt_abandoned, opt_control, opt_depth, opt_anchor, truth_bit, io, ic',
    openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq]
  disk e1 he
  rotate_left
  · go
    exact Reading.bad (Reading.attr rd sp _) ref err he rfl (isExc _ _)
  · go
    exact Reading.lost (Reading.attr rd sp _) hf ref he rfl rfl rfl
  have hue := he.supply
  have hqe := he.next hq
  clear he
  have ln := g.next
  have n1 : i ≠ s.next := by omega
  ev [fs, h, storeOp, nameBeq, n1]
  here s2 hs2
  have rd2 : Reading q r i c j n low s0 (openFs2 r c j z ++ [(n!"strict", boolV true), (n!"status", boolV false),
      (n!"closed", boolV z.dev.closed), (n!"locked", boolV z.dev.locked), (n!"abandoned", boolV z.dev.abandoned), (n!"control", nat 2),
      (n!"depth", nat z.dev.depth)]) L s2 := by
    subst hs2
    exact Reading.cell (Reading.alloc (Reading.env (Reading.attr rd sp _) hue hqe) sp _) sp _ _ ln
  have oc2 : s2.cell o = some (.dict (optPairs z)) := by
    subst hs2
    simp only [cell_setCell, cell_alloc, cell_setEnv, next_setEnv, next_setCell, Nat.ne_of_lt ox, io, ite_false]
    exact oc
  have ox2 : o < s2.next := by subst hs2; exact Nat.lt_succ_of_lt ox
  clear hs2 rd eo ec ep oc
  obtain ⟨h2, hq2, u2, g2, hw2, eo2, ec2, ep2, _, _⟩ := id rd2
  ev [h2, eo2, oc2, bo, b0, opt_anchor, io, openFs2, openFs1, openFs0, List.cons_append, List.nil_append, nameBeq]
  exact next _ _ (Reading.attr rd2 sp _) hp hn ⟨o, bo, lo, ox2, by rw [cell_setCell, ite_eq_right io]; exact oc2⟩
end
end BCRun
