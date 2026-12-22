import BCRun.Mark
import BCRun.Comp
import BCRun.Answers

set_option autoImplicit false

/-! `Endpoint.open_with_receipt`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def openWithReceipt_sc : Scope := ⟨[n!"self", n!"tag", n!"old_session", n!"tables", n!"columns", n!"row", n!"key",
  n!"masks", n!"old", n!"left", n!"secret", n!"expected", n!"state"], [], [], Endpoint_openWithReceipt_around.imports⟩

/-- The secret of a store, if its eight root masks are present. -/
def heldOf (d : Host.Device) : Option Bytes :=
  let roots := (Host.Sql.ordered ((Host.Sql.names d.masks).filter fun i => 8 ≤ i && i ≤ 15)).filterMap (Host.Sql.value d.masks)
  if roots.length = 8 then some (d.dataKey ++ d.roundKey ++ roots.flatten) else none

@[bc] theorem role_roleV (r : Host.Role) : roleOf (roleV r) = some r := by cases r <;> rfl
@[bc] theorem minus_one (l : Nat) : intV (((l + 1 : Nat) : Int) - ((1 : Nat) : Int)) = nat l := by
  rw [Int.natCast_add, Int.add_sub_cancel]; rfl

theorem heldSecret_tr (r : Ref) : Host.Sql.heldSecret r = Host.Sql.ask r heldOf := rfl

theorem heldSecret_eq (d : Host.Device) : heldSecret d = optB (heldOf d) := by
  unfold heldSecret heldOf Host.Sql.ordered Host.Sql.names Host.Sql.value keys
  dsimp only
  split
  · rfl
  · rfl

/-- A dictionary display `{"state": .., ..}`. -/
theorem Reports.new {s s1 : St} {st : V} {kvs : List (V × V)} (h : s.next ≤ s1.next) :
    Reports s (s1.alloc (.dict ((strV n!"state", st) :: kvs))) st (.obj (.ref s1.next)) fun _ => True :=
  ⟨s1.next, _, rfl, cell_new _ _, h, Nat.lt_succ_self _, by simp only [dictFind, strV, eqV_lit, constEq]; rfl, trivial⟩

/-- The widths with which `receipt_parts` and `receipt_tags` do not refuse the values of a store that waits for a
receipt, and a number of checks that SQLite takes. -/
structure ReceiptFits (label : Nat) (d : Host.Device) (o : Host.Opening) : Prop where
  key : o.key.length = 736
  masks : o.masks.length = 64
  old : o.old < 18446744073709551616
  label : label < 18446744073709551616
  secret : ∀ x, heldOf d = some x → x.length = 2272
  left : o.left < 9223372036854775808

open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host in
/-- The block `with self._step():`. -/
def openStep (C : Crypto) (r : Ref) (tag : Bytes) (old_session : Nat) : HM (Word ⊕ Nat × Word) := do
  mayRefuse
  mayRefuse
  let row ← Sql.ask r Device.opening
  match row with
  | none => do
    let t7 ← attr r Handle.locked
    if t7 then raise else pure (Sum.inl Word.opened)
  | some row => do
    if (decide (old_session ≠ row.old)) then raise else do
      if (decide (tag.length ≠ row.masks.length)) then raise else do
        let secret ← Sql.heldSecret r
        let role ← attr r Handle.role
        let session ← attr r Handle.label
        let expected := secret.map fun s => C.receipt role row.key row.masks row.old session s
        let (state, left) ← (if (decide (expected = some tag)) then do
            let _ ← Sql.setDev r fun d => {d with opening := none}
            let _ ← Sql.setDev r fun d => {d with locked := false}
            let state := Word.opened
            pure (state, row.left)
          else do
            let left := row.left - 1
            let _ ← Sql.setDev r fun d => {d with opening := d.opening.map fun o => {o with left := left}}
            let state := Word.waitingReceipt
            let state ← (if (decide (left ≤ 0)) then do
                let _ ← Sql.setDev r fun d => {d with opening := none}
                let _ ← Sql.setDev r fun d => {d with abandoned := true, closed := true}
                let state := Word.needsNew
                pure state
              else do
                pure state)
            pure (state, left))
        pure (Sum.inr (left, state))

open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host in
theorem openWithReceipt_eq (C : Crypto) (r : Ref) (tag : Bytes) (old : Nat) : Endpoint.openWithReceipt C r tag old = (do
    let t4 ← attr r Handle.abandoned
    if t4 then pure Word.needsNew else do
      let t5 ← attr r Handle.closed
      if t5 then raise else do
        let t6 ← Endpoint.step r (openStep C r tag old)
        match t6 with
        | .inl v => pure v
        | .inr (_, state) => do
          let () ← (if (decide (state = Word.opened)) then do
              setAttr r fun h => {h with locked := false}
              pure ()
            else do
              let () ← (if (decide (state = Word.needsNew)) then do
                  setAttr r fun h => {h with abandoned := true, closed := true}
                  pure ()
                else do
                  pure ())
              pure ())
          pure state) := by
  unfold Endpoint.openWithReceipt openStep; rfl

/-- `"opening" in tables` -/
theorem has_opening (s : St) (i : Nat) (h : s.cell i = some (.set tableNames)) :
    containsV (.lit (.str n!"opening")) (.obj (.ref i)) s = (.ok true, s) := by
  have he : elems s (.obj (.ref i)) = some tableNames := by unfold elems; dsimp only; rw [h]
  unfold containsV; rw [he]
  simp only [tableNames, bc]

/-- `"key" in columns`, and `"digest" in columns` -/
theorem has_key (s : St) (i : Nat) (h : s.cell i = some (.set [.lit (.str n!"id"), .lit (.str n!"key"),
      .lit (.str n!"masks"), .lit (.str n!"old_session"), .lit (.str n!"attempts_left")])) :
    containsV (.lit (.str n!"key")) (.obj (.ref i)) s = (.ok true, s) := by
  unfold containsV elems; dsimp only; rw [h]; simp only [bc]
theorem has_digest (s : St) (i : Nat) (h : s.cell i = some (.set [.lit (.str n!"id"), .lit (.str n!"key"),
      .lit (.str n!"masks"), .lit (.str n!"old_session"), .lit (.str n!"attempts_left")])) :
    containsV (.lit (.str n!"digest")) (.obj (.ref i)) s = (.ok false, s) := by
  unfold containsV elems; dsimp only; rw [h]; simp only [bc]

/-- `a, b, *c = t` for a tuple of six. -/
@[bc] theorem unpack_six (a b c d e f : V) (s : St) : unpackM 2 (some (3 - 2 - 1)) (.tup [a, b, c, d, e, f]) s =
    (.ok fun i => ([a, b, .obj (.ref s.next)][i]?).getD noneV, s.alloc (.list [c, d, e, f])) := by
  unfold unpackM elems
  refine Prod.ext (congrArg Except.ok (funext fun i => ?_)) rfl
  match i with
  | 0 | 1 | 2 => rfl
  | i + 3 => rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- The store has been changed. -/
theorem other {s1 s2 : St} {r : Ref} {x : Host.Store} {P : Prop} (hx : s1.world.store r = some x)
    (v : Option Host.Opening) (ne : x.dev.opening ≠ v) (g : s2.world.store r = s1.world.store r)
    (h : (s2.world.store r).map (fun y => y.dev.opening) = some v) : P := by
  rw [g, hx] at h
  injection h with h
  exact absurd h ne

set_option hygiene false in
/-- The receipt is wrong: both ways to this point have the same end. -/
local macro "wrong" tail:ident : tactic => `(tactic| (
  here s3 hs
  vars L hL
  have k3 : Stop q (supply s1.env) 0 r a n s1 w s3 w n x := by
    subst hs; exact ⟨by go, by calm, by left, by posts f2, by go, by go⟩
  have a1 : L n!"self" = some (.obj (.ref a.obj)) := by subst hL; simp only [bc]
  have a2 : L n!"left" = some (nat l) := by subst hL; simp only [bc]
  clear hs hL
  rw [Grow.txns (PostM.grow p2)]
  revert s3 L
  exact Shared.out $tail))

set_option maxHeartbeats 1000000 in
/-- `self.open_with_receipt(tag, old_session)`: Alice's new store takes Bob's receipt, or counts a wrong one. -/
theorem raw_openWithReceipt (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) (tag : Bytes) (old : Nat)
    (left : ∀ x o, w.store r = some x → x.dev.opening = some o → 1 ≤ o.left)
    (fits : q → ∀ x o, w.store r = some x → x.dev.opening = some o → ReceiptFits (w.handle r).label x.dev o) :
    Ends q s.txns (Host.Endpoint.openWithReceipt C r tag old) w (supply s.env)
      (fun x v s' w' => Reports s s' (receiptWordV x) v (fun _ => True) ∧ PostM 1 r a n s w s' w')
      (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 3) .Endpoint_openWithReceipt none y [.obj (.ref a.obj), bytesV tag, labelV old] [] s) := by
  refine of_tree Endpoint_openWithReceipt_same C (d+2) .Endpoint_openWithReceipt none rfl y _ _ s openWithReceipt_sc
    [n!"self", n!"tag", n!"old_session"] false 6 rfl rfl (by rfl) rfl rfl rfl ?_
  parts e
  ev [Endpoint_openWithReceipt_src, Src.eval, Endpoint_openWithReceipt_body, h, e.obj]
  rw [openWithReceipt_eq]
  simp only [tr]
  rcases hb : (w.handle r).abandoned with _ | _
  rotate_left
  · go
    returns (.pure _), ⟨.new (Nat.le_refl _), by posts f⟩
  rcases hc : (w.handle r).closed with _ | _
  rotate_left
  · go
    raises .raise, (by posts f)
  go
  piece step_with (K := fun x fl L s2 _ => (x = .inl .opened ∧ ∃ v, fl = .ret v ∧
      Reports s s2 (receiptWordV .opened) v fun _ => True) ∨
    ∃ left st v, x = .inr (left, st) ∧ (st = .opened ∨ st = .waitingReceipt ∨ st = .needsNew) ∧ fl = .go ∧
      L n!"self" = some (.obj (.ref a.obj)) ∧ L n!"state" = some (receiptWordV st) ∧ L n!"left" = some v)
    h hq f e ht hm (by go) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f z
    have hn1 := st.next
    clear st
    have fs1 := f1.store
    parts e1
    unfold openStep
    simp only [tr]
    go
    op e2
    refine Done.stepL (.done rfl) ?_
    go
    ev [has_opening]
    go
    op e3
    refine Done.stepL (.done rfl) ?_
    go
    ev [has_opening]
    go
    ev [has_key]
    go
    ev [has_digest]
    go
    ev [has_opening]
    go
    here s2 hs
    have k2 : Stop q (supply s1.env) 0 r a n s1 w s2 w n x := by
      subst hs
      exact ⟨by go, by assumption, by left, by posts f1, by go, by go⟩
    clear hs e1 f1 fs1 h1 q1
    resume k2
    rcases ho : x.dev.opening with _ | o
    · op e4
      tr1 [fs2, hw2]
      simp only [ho, tr]
      rcases hl : (w.handle r).locked with _ | _
      · go
        have := p2.grow.next
        returns (.pure _), ⟨⟨by dsimp only; posts f2, fun _ g => by go⟩, .inl ⟨rfl, _, rfl, .new (by simp only [bc]; omega)⟩⟩
      · go
        raises .raise, (by posts f2)
    · obtain ⟨l, hl⟩ : ∃ l, o.left = l + 1 := ⟨o.left - 1, by have := left x o (by rw [fs2]; exact hw2) ho; omega⟩
      have hfit := fun g => fits g x o (by rw [fs2]; exact hw2) ho
      obtain ⟨key, masks, prev, lft⟩ := o
      dsimp only at hl
      subst hl
      op e4
      tr1 [fs2, hw2]
      simp only [ho, tr]
      go
      by_cases h3 : old = prev
      rotate_left
      · go
        raises .raise, (by posts f2)
      subst h3
      go
      by_cases h4 : tag.length = masks.length
      rotate_left
      · go
        raises .raise, (by posts f2)
      go
      simp only [heldSecret_tr, tr]
      op e5
      simp only [heldSecret_eq]
      apply shared
      rotate_left
      · intro tail
        rcases hh : heldOf x.dev with _ | z
        · tr1 [fs2, hw2]
          simp only [hh, tr, Option.map_none]
          ev [optB]
          go
          wrong tail
        · ev [optB]
          go
          by_cases w1 : old < 18446744073709551616 ∧ (w.handle r).label < 18446744073709551616 ∧ z.length = 2272
          rotate_left
          · go
            have nq : ¬q := fun g => w1 ⟨(hfit g).old, (hfit g).label, (hfit g).secret z hh⟩
            raises (.bind_raised (.refused nq)), (by posts f2)
          by_cases w2 : key.length = 736 ∧ masks.length = 64
          rotate_left
          · obtain ⟨w3, w4, w5⟩ := w1
            go
            have nq : ¬q := fun g => w2 ⟨(hfit g).key, (hfit g).masks⟩
            raises (.bind_raised (.refused nq)), (by posts f2)
          obtain ⟨w3, w4, w5⟩ := w1
          obtain ⟨w1, w2⟩ := w2
          tr1 [fs2, hw2]
          simp only [hh, tr, Option.map_some, Option.some.injEq]
          go
          by_cases hr : C.receipt (w.handle r).role key masks old (w.handle r).label z = tag
          · go
            op e6
            tr1 [fs2, hw2]
            go
            op e7
            tr1 [fs2, hw2]
            go
            returns (.pure _), ⟨⟨by dsimp only; posts f2.putStore, fun _ g => ?_⟩, .inr ⟨_, .opened, noneV, rfl, .inl rfl, rfl, by go, by go; rfl, by go; done⟩⟩
            exact other hx none (by rw [ho]; simp) g (by simp only [bc, Option.map_some])
          · go
            wrong tail
      intro s3 L3 k3 a1 a2
      have hs3 := p2.grow.next
      clear m2 q2 u2 hw2 ec2 fs2 eo2 lo2 ld2 lp2 no2 np2 nd2 no2' np2' nd2'
      clear e2 f2 p2 hs3
      resume k3
      op e6
      by_cases hb : l < 9223372036854775808
      rotate_left
      · go
        have nq : ¬q := fun g => hb (by have := (hfit g).left; dsimp only at this; omega)
        raises (.bind_raised (.refused nq)), (by posts f2)
      tr1 [fs2, hw2]
      go
      simp only [Nat.add_sub_cancel, Nat.le_zero_eq]
      by_cases h0 : l = 0
      · subst h0
        go
        op e7
        tr1 [fs2, hw2]
        go
        op e8
        tr1 [fs2, hw2]
        go
        returns (.pure _), ⟨⟨by dsimp only; posts f2.putStore, fun _ g => ?_⟩, .inr ⟨_, .needsNew, nat 0, rfl, .inr (.inr rfl), rfl, by go, by go; rfl, by go; done⟩⟩
        exact other hx none (by rw [ho]; simp) g (by simp only [bc, Option.map_some])
      · go
        returns (.pure _), ⟨⟨by dsimp only; posts f2.putStore, fun _ g => ?_⟩, .inr ⟨_, .waitingReceipt, nat l, rfl, .inr (.inl rfl), rfl, by go, by go; rfl, by go; done⟩⟩
        exact other hx (some ⟨key, masks, old, l⟩) (by rw [ho]; simp) g (by simp only [bc, Option.map_some])
  rintro x fl L s3 w3 h3 q3 ⟨p3, s2, w2, hx, lt, _⟩
  rcases hx with ⟨rfl, v, rfl, i, kvs, hv, hc2, hi, hi2, hk⟩ | ⟨left, st, v, rfl, hst, rfl, g1, g2, g3⟩
  · ev []
    have hc3 := (lt.cells i hi2 (by omega) (by omega)).trans hc2
    exact Ends.returns h3 q3 (.pure _) ⟨⟨i, kvs, hv, hc3, hi, Nat.lt_of_lt_of_le hi2 lt.next, hk⟩, p3⟩
  obtain ⟨n3, e3, _, _⟩ := p3.ep
  have f3 := p3.files
  have hn3 := p3.grow.next
  parts e3
  rcases hst with rfl | rfl | rfl
  · replace g2 : L n!"state" = some (.lit (.str n!"opened")) := g2
    go
    returns (.pure _), ⟨.new (by simp only [bc]; omega), PostM.next (c2 := 0) p3 e3 ?_ (by omega)⟩
    obtain ⟨kvs3, ep3, hp3⟩ := e3.pend
    marks e3, n3, (f3.withHandle _), hp3
  · replace g2 : L n!"state" = some (.lit (.str n!"waiting_for_receipt")) := g2
    go
    returns (.pure _), ⟨.new (by omega), by posts f3⟩
  · replace g2 : L n!"state" = some (.lit (.str n!"needs_new_provisioning")) := g2
    go
    returns (.pure _), ⟨.new (by simp only [bc]; omega), PostM.next (c2 := 0) p3 e3 ?_ (by omega)⟩
    obtain ⟨kvs3, ep3, hp3⟩ := e3.pend
    marks e3, n3, (f3.withHandle _), hp3

end BCRun
