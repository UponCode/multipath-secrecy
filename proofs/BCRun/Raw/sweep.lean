import BCRun.Mark
import BCRun.Reads

set_option autoImplicit false

/-! `Endpoint._sweep`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def sweep_sc : Scope := ⟨[n!"self", n!"row", n!"committed", n!"path"], [], [], Endpoint_sweep_around.imports⟩

/-- Every store has the table `intent`. -/
theorem has_intent (i : Nat) (s : St) (h : s.cell i = some (.set tableNames)) :
    containsV (.lit (.str n!"intent")) (.obj (.ref i)) s = (.ok true, s) := by
  have he : elems s (.obj (.ref i)) = some tableNames := by unfold elems; dsimp only; rw [h]
  unfold containsV; rw [he]
  simp only [tableNames, bc]

/-- The row of the table `intent`. -/
def intentV : Option Ref → V
  | none => noneV
  | some p => .tup (placeRow p)

set_option hygiene false in
/-- The second step: the row of `intent` is deleted. -/
local macro "forgotten" : tactic => `(tactic| (
  try go
  rw [← u2]
  piece step_with (K := fun _ fl _ _ _ => fl = .go) m2 q2 f2 e2 (by rw [p2.grow.txns]; exact ht)
    (fun y => by have := hm y; have := p2.mark; omega) (by go) ?_
  · intro x s6 z st
    obtain ⟨h6, q6, f6, e6, hx⟩ := st.body f2 z
    clear st
    parts e6
    have fs := f6.store
    go
    op e7
    tr1 [fs, hx]
    rcases hi : x.intent with _ | z
    · have hs : ({x with intent := none} : Host.Store) = x := by rw [← hi]
      go
      exact Ends.ret (by left) h6 (by assumption) (.pure _) ⟨⟨by posts (f6.putSame hx), fun _ _ => by go⟩, rfl⟩
    · go
      exact Ends.ret (by left) h6 (by assumption) (.pure _) ⟨⟨by posts f6.putStore, fun _ hs => absurd hs (by
        go; exact some_ne (·.intent) (by rw [hi]; exact fun h => nomatch h))⟩, rfl⟩
  · rintro x fl L s7 w7 h7 q7 ⟨p7, _, _, rfl, _, _⟩
    ev []
    exact Ends.returns h7 q7 (.pure _) ⟨rfl, PostM.next p2 e2 p7 (by omega)⟩))

set_option hygiene false in
/-- One staged file is done with: a stop. -/
local macro "swept" s3:ident w3:ident k3:ident f3:term : tactic => `(tactic| (
  here $s3 hs3
  there $w3 hw3
  have $k3 : Rest q u 1 r a n s w $s3 $w3 := by
    subst hs3 hw3
    exact ⟨m2, by assumption, by left, by posts $f3⟩
  have it : St.cell $s3 s2.next = some (.iter []) := by subst hs3; go
  clear hs3 hw3
  depart
  proceed $k3
  clear fs2))

set_option hygiene false in
/-- The second staged file, the anchor. -/
local macro "second" s3:ident : tactic => `(tactic| (
  opFile e5
  rcases hs : (Snap.world (St.toSnap $s3)).stagedAnchor p with _ | z
  · refine Done.step .durable ?_
    go
    swept s5 w5 k5 (f2.noAnchor hs)
    forgotten
  · go
    opDurable e6 (unlink_anchor hs) (f2.dropAnchor p)
    refine Done.step .durable ?_
    go
    swept s5 w5 k5 (f2.dropAnchor p)
    forgotten))

/-- `self._sweep()`: two steps, and the staged files between them. -/
theorem raw_sweep (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hm : q → (w.handle r).mark + 2 < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.sweep r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ PostM 2 r a n s w s' w') (fun s' w' => PostM 2 r a n s w s' w')
      (call C (d + 3) .Endpoint_sweep none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_sweep_same C (d+2) .Endpoint_sweep none rfl y _ _ s sweep_sc
    [n!"self"] false 3 rfl rfl (by rfl) rfl rfl rfl ?_
  ev [Endpoint_sweep_src, Src.eval, Endpoint_sweep_body, h, e.obj]
  simp only [Host.Endpoint.sweep]
  piece step_with (K := fun x fl L _ _ => fl = .go ∧ ∃ (o : Option Ref) (b : Bool), x = .inr (o, b) ∧
      L = ((bindAll [n!"self"] [.obj (.ref a.obj)]).set n!"row" (some (intentV o))).set n!"committed" (some (boolV b)))
    h hq f e ht (fun y => by have := hm y; omega) (by ev [h, e.obj]) ?_
  · intro x s1 z st
    obtain ⟨h1, q1, f1, e1, hx⟩ := st.body f z
    clear st
    have eo := e1.obj
    have ec := e1.conn
    have fs := f1.store
    have lo := e1.obj_lt
    have ld := e1.db_lt
    have nd := e1.obj_db
    have nd' := nd.symm
    simp only [Host.Sql.intent, Host.Sql.ask, tr]
    ev [h1, eo, ec]
    op e2
    ev [h1, hx, storeIn, eo, ec]
    rw [has_intent _ _ (by ev [])]
    ev [h1, eo, ec, lo, ld, Nat.ne_of_lt ld, Nat.ne_of_lt lo]
    op e3
    tr1 [fs, hx]
    have real : ∀ s' : St, s'.cell a.db = s1.cell a.db → (q → s'.world.store r = s1.world.store r →
        s'.cell a.db = some (.conn (.store r) true n)) := fun s' h' _ _ => h'.trans ec
    rcases hi : x.intent with _ | p <;>
    · ev [h1, hx, hi, eo, ec, lo, ld, Nat.ne_of_lt ld, Nat.ne_of_lt lo]
      op e4
      tr1 [fs, hx, hi]
      rcases hr : x.dev.record with _ | z <;>
      · go
        exact Ends.ret (by left) h1 ‹_› (.pure _)
          ⟨⟨by posts f1, real _ (by ev [ld, Nat.ne_of_lt ld])⟩, rfl, _, _, rfl, rfl⟩
  · rintro x fl L s2 w2 h2 q2 ⟨p2, _, _, ⟨rfl, o, b, rfl, rfl⟩, _, _⟩
    have k : Rest q (supply s2.env) 1 r a n s w s2 w2 := ⟨h2, q2, rfl, p2⟩
    generalize supply s2.env = u at k ⊢
    clear h2 q2 p2 h hq f e
    rcases o with _ | p
    · obtain ⟨m2, q2, u2, p2⟩ := k
      ev [intentV]
      exact Ends.ret u2 m2 q2 (.pure _) ⟨rfl, p2.mono (by omega)⟩
    · proceed k
      clear fs2
      ev [m2, intentV]
      cases b
      · go
        simp only [Host.dropStaged, tr]
        opFile e3
        rcases hs : s2.world.staged p with _ | z
        · refine Done.step .durable ?_
          go
          swept s3 w3 k3 (f2.noStore hs)
          second s3
        · go
          opDurable e4 (unlink_store hs) (f2.dropStore p)
          refine Done.step .durable ?_
          go
          swept s3 w3 k3 (f2.dropStore p)
          second s3
      · go
        simp only [tr]
        forgotten

end BCRun
