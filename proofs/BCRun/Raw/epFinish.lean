import BCRun.Raw.samePlace
import BCRun.Mark
import BCRun.Reads
import BCRun.Hex
import BCRun.StatusVals

set_option autoImplicit false

/-! `Endpoint._finish`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def epFinish_sc : Scope := ⟨[n!"self", n!"record", n!"store", n!"anchor", n!"path", n!"seen"], [], [],
  Endpoint_finish_around.imports⟩

attribute [bc] recordCell

@[bc] theorem session_abandoned (d : Host.Device) :
    (sessionState d = 6518789726685574882660) = (d.abandoned = true) := by
  unfold sessionState
  cases d.abandoned <;> cases d.closed <;> cases d.locked <;> cases d.opening.isSome <;> decide

/-- A staged file and a file under its final name are one file, or one of them is missing. -/
structure OneFile (w : World) (p : Ref) : Prop where
  anchor : w.stagedAnchor p = none ∨ w.anchor p = none ∨ w.stagedAnchor p = w.anchor p
  store : w.staged p = none ∨ w.store p = none ∨ w.staged p = some (w.store p)

/-- The first half of `moveStaged`: the anchor. -/
def moveAnchor (p : Ref) : HM Unit := do
  let a ← Host.look fun w => (w.stagedAnchor p, w.anchor p)
  if a.1.isSome then
    if a.2.isNone then Host.durable fun w => {w with anchor := Host.put w.anchor p a.1}
    else Host.mayRefuse
    Host.durable fun w => {w with stagedAnchor := Host.put w.stagedAnchor p none}
/-- The second half: the store. -/
def moveStore (p : Ref) : HM Unit := do
  let s ← Host.look fun w => (w.staged p, w.store p)
  if s.1 = some none then Host.raise
  if s.1.isSome then
    if s.2.isNone then Host.durable fun w => {w with store := Host.put w.store p (s.1.getD none)}
    else Host.mayRefuse
    Host.durable fun w => {w with staged := Host.put w.staged p none}
/-- What `_finish` reports. -/
def finishTail (r : Ref) (o : Host.Handover) : HM Host.Word := do
  let t2 ← Host.look fun w => (w.store o.place).isNone || (w.anchor o.place).isNone
  if t2 then pure .needsNew else do
    let seen ← Host.peek o.place
    let role ← Host.attr r Host.Handle.role
    if seen.dev.label ≠ o.next ∨ seen.role ≠ role then Host.raise
    if seen.dev.abandoned then pure .needsNew else pure (if o.issuer then .handedOut else .taken)

theorem finish_eq (r : Ref) (o : Host.Handover) : Host.Endpoint.finish r o = (do
    moveAnchor o.place
    moveStore o.place
    finishTail r o) := by
  unfold Host.Endpoint.finish Host.moveStaged moveAnchor moveStore finishTail
  simp only [tr]

/-- A store of which only a part was written is not moved. -/
theorem moveStore_partial {q : Prop} {o : Host.Handover} {r : Ref} {w : World} (h : w.staged o.place = some none) (u : Supply) :
    Runs q (moveStore o.place >>= fun _ => finishTail r o) w u .raised w u := by
  unfold moveStore
  refine .bind_raised (.bind (.done (a := (some none, w.store o.place)) (w1 := w) (by simp only [h])) ?_)
  exact .bind_raised .raise

set_option hygiene false in
/-- The anchor is done with: the common point of the branches. -/
local macro "halfway" tail:ident f3:term : tactic => `(tactic| (
  here s2 hs
  there w2 hw
  have k2 : Rest q (supply s.env) 0 r a n s w s2 w2 := by subst hs hw; exact ⟨h, by assumption, by left, by posts $f3⟩
  have it : s2.cell s.next = some (.iter []) := by subst hs; go
  have hc2 : s2.cell j = some (recordCell o) := by subst hs; go
  have one2 : q → s2.world.staged o.place = none ∨ s2.world.store o.place = none ∨
    s2.world.staged o.place = some (s2.world.store o.place) := fun y => by subst hs; exact (one y).store
  clear hs hw
  revert s2 w2
  exact Shared.out $tail))

set_option hygiene false in
/-- The store is done with: the common point of the branches. -/
local macro "finished" tail:ident f3:term : tactic => `(tactic| (
  here s3 hs
  there w3 hw
  have k3 : Rest q (supply s.env) 0 r a n s w s3 w3 := by
    subst hs hw; exact ⟨m2, by assumption, by left, by posts $f3⟩
  have hc3 : s3.cell j = some (recordCell o) := by subst hs; go
  clear hs hw
  depart
  revert s3 w3
  exact Shared.out $tail))

theorem raw_epFinish (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Host.Handover) (j : Nat) (hj : j < s.next) (hc : s.cell j = some (recordCell o))
    (hp : o.place ≠ r) (one : q → OneFile s.world o.place) :
    Ends q s.txns (Host.Endpoint.finish r o) w (supply s.env)
      (fun x v s' w' => v = wordV x ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_finish none y [.obj (.ref a.obj), .obj (.ref j)] [] s) := by
  refine of_tree Endpoint_finish_same C d .Endpoint_finish none rfl y _ _ s epFinish_sc
    [n!"self", n!"record"] false 3 rfl rfl (by rfl) rfl rfl rfl ?_
  parts e
  ev [Endpoint_finish_src, Src.eval, Endpoint_finish_body, h, e.obj, hc]
  rw [finish_eq]
  simp only [moveAnchor, tr]
  apply shared
  rotate_left
  · intro tail
    op e1
    rcases ha : s.world.stagedAnchor o.place with _ | z
    · refine Done.step (.done (a := (none, w.anchor o.place)) (w1 := w) (by rw [f.stagedAnchor, ha])) ?_
      go
      halfway tail f
    refine Done.step (.done (a := (some z, w.anchor o.place)) (w1 := w) (by rw [f.stagedAnchor, ha])) ?_
    go
    rcases hb : s.world.anchor o.place with _ | z'
    · rw [show w.anchor o.place = none by rw [f.anchor, hb]]
      go
      opFile e2
      go
      opDurable e3 (link_anchor ha hb) (f.linkAnchor o.place (some z))
      refine Done.step .durable ?_
      have f1 := f.linkAnchor o.place (some z)
      go
      opDurable e4 (unlink_anchor ha) ((f.linkAnchor o.place (some z)).dropAnchor o.place)
      refine Done.step .durable ?_
      go
      halfway tail ((f.linkAnchor o.place (some z)).dropAnchor o.place)
    · rw [show w.anchor o.place = some z' by rw [f.anchor, hb]]
      go
      op e2
      go
      op e3
      by_cases hd : (some z : Option (Nat × Nat)) = some z'
      · refine Done.step (.done rfl) ?_
        go
        opDurable e4 (unlink_anchor ha) (f.dropAnchor o.place)
        refine Done.step .durable ?_
        go
        halfway tail (f.dropAnchor o.place)
      · go
        have nq : ¬q := fun y => by
          rcases (one y).anchor with x | x | x
          · rw [ha] at x; exact nomatch x
          · rw [hb] at x; exact nomatch x
          · rw [ha, hb] at x; exact hd x
        raises (.bind_raised (.refused nq)), (by posts f)
  intro s2 w2 k2 it hc2 one2
  have hp' : r ≠ o.place := Ne.symm hp
  have hj2 : j < s2.next := Nat.lt_of_lt_of_le hj k2.post.grow.next
  clear one hc
  have stop := moveStore_partial (q := q) (o := o) (r := r) (w := w2)
  simp only [moveStore, tr] at stop ⊢
  apply shared
  rotate_left
  · intro tail
    proceed k2
    clear fs2
    op v1
    rcases ha : s2.world.staged o.place with _ | _ | x
    · refine Done.step (.done (a := (none, w2.store o.place)) (w1 := w2) (by rw [f2.staged, ha])) ?_
      go
      finished tail f2
    · -- only a part of the store was written: it is not moved
      have stop := stop (by rw [f2.staged, ha])
      go
      op v2
      rcases hb : s2.world.store o.place with _ | x'
      · go
        opBad v3 (link_partial ha) stop
      · have hd : (some none : Option (Option Host.Store)) ≠ some (some x') := by simp
        go
        op v3
        go
        raises (stop _), (by posts f2)
    refine Done.step (.done (a := (some (some x), w2.store o.place)) (w1 := w2) (by rw [f2.staged, ha])) ?_
    have hx : (some (some x) : Option (Option Host.Store)) ≠ some none := by simp
    rcases hb : s2.world.store o.place with _ | x'
    · rw [show w2.store o.place = none by rw [f2.store, hb]]
      go
      opFile v2
      go
      opDurable v3 (link_store ha hb) (f2.linkStore o.place (some x))
      refine Done.step .durable ?_
      have f1 := f2.linkStore o.place (some x)
      go
      opDurable v4 (unlink_store ha) ((f2.linkStore o.place (some x)).dropStore o.place)
      refine Done.step .durable ?_
      go
      finished tail ((f2.linkStore o.place (some x)).dropStore o.place)
    · rw [show w2.store o.place = some x' by rw [f2.store, hb]]
      go
      op v2
      go
      op v3
      by_cases hd : (some (some x) : Option (Option Host.Store)) = some (some x')
      · refine Done.step (.done rfl) ?_
        go
        opDurable v4 (unlink_store ha) (f2.dropStore o.place)
        refine Done.step .durable ?_
        go
        finished tail (f2.dropStore o.place)
      · go
        have nq : ¬q := fun y => by
          rcases one2 y with x | x | x
          · rw [ha] at x; exact nomatch x
          · rw [hb] at x; exact nomatch x
          · rw [ha, hb] at x; exact hd x
        raises (.bind_raised (.refused nq)), (by posts f2)
  clear stop k2 it hc2 one2
  intro s3 w3 k3 hc3
  proceed k3
  have hj3 : j < s3.next := Nat.lt_of_lt_of_le hj p2.grow.next
  simp only [finishTail, Host.peek, tr]
  op v1
  rcases hs : s3.world.store o.place with _ | x
  · refine Done.step (.done (a := true) (w1 := w3) (by simp only [f2.store, hs]; rfl)) ?_
    go
    returns (.pure _), ⟨rfl, by posts f2⟩
  go
  op v2
  rcases ha : s3.world.anchor o.place with _ | z
  · refine Done.step (.done (a := true) (w1 := w3) (by simp only [f2.store, f2.anchor, hs, ha]; rfl)) ?_
    go
    returns (.pure _), ⟨rfl, by posts f2⟩
  refine Done.step (.done (a := false) (w1 := w3) (by simp only [f2.store, f2.anchor, hs, ha]; rfl)) ?_
  go
  op v3
  tr1 [fs2, hs]
  by_cases hl : x.dev.label = o.next
  rotate_left
  · go
    raises .raise, (by posts f2)
  by_cases hr : x.role = (w3.handle r).role
  rotate_left
  · go
    raises .raise, (by posts f2)
  go
  rcases hb : x.dev.abandoned with _ | _
  · cases hi : o.issuer <;>
    · go
      returns (.pure _), ⟨rfl, by posts f2⟩
  · go
    returns (.pure _), ⟨rfl, by posts f2⟩

end BCRun
