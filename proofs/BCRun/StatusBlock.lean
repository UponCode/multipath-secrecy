import BCRun.StatusHost

set_option autoImplicit false

/-! The block `with ep._step():` of `Core.status`: eight queries. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role Store Device Handle Spot Status Word)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

theorem status_inner (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (L : PyBC.Env Obj) (hs : L n!"self" = some (.obj (.ref c)))
    (he : L n!"ep" = some (.obj (.ref a.obj))) (t : HM (Option Spot × Nat × Nat × Bool × Nat))
    (hr : Reads q t r w (supply s.env) (statusX (w.handle r))) :
    Done (EndsL q s.txns t w (supply s.env)
      (fun x fl L' s' w' => fl = .go ∧ w' = w ∧ s'.world = s.world ∧ Grow [] s s' ∧ ∃ z, w.store r = some z ∧
        StatusL (w.handle r) z.dev a c L' ∧ x = statusX (w.handle r) z)
      (fun _ s' w' => w' = w ∧ s'.world = s.world ∧ Grow [] s s'))
      (evalSs (prims C (call C (d + 1)) .Core_status y) 0 status_sc status_block none L s) := by
  have fs := f.store
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  obtain ⟨oc, ol, oo⟩ := o
  ev [status_block, h, hs, he, eo, ec, oc]
  opR e1
  rcases hw : s.world.store r with _ | z
  · go
    raises hr.no (by rw [fs, hw]), ⟨rfl, rfl, by grows⟩
  have hz := hr.ok z (by rw [fs, hw])
  go
  opR e2
  go
  rw [options_dict]
  have p1 := optPairs_phase z
  have p2 := optPairs_outstanding z
  go
  by_cases ho : z.dev.outstanding = 0 <;>
  · go
    opR e3
    go
    by_cases ha : (w.handle r).role = .alice
    · go
      opR e4
      go
      opR e5
      go
      rw [missing_val (r := r) (a := a) (c := c) (h := w.handle r) (out := outOf (w.handle r) z.dev)
        (reserved := ((Host.Sql.names z.dev.chunks).filter fun i => 8 ≤ i && i ≤ 7 + 4).length) (starts := z.dev.starts)
        _ _ _ _ _ ⟨?_, ?_, ⟨kvs, ?_, hp.empty⟩, ?_⟩ ?_ ?_ ?_ ?_ ?_]
      rotate_left
      · exact h
      · simp only [bc, eo]
      · simp only [bc, ep]
      · simp only [bc, oc]
      · simp only [bc, he]
      · simp only [bc, outOf, ho, optSpotV, spotV]
      · simp only [bc]; rfl
      · simp only [bc]
      · simp only [bc]
      go
      opR e6
      go
      opR e7
      go
      opR e8
      go
      returns hz, ⟨rfl, rfl, rfl, by grows, z, rfl, ?_, rfl⟩
      refine ⟨?_, ?_, ⟨_, by simp only [bc]; rfl⟩, ?_, ?_, ⟨_, by simp only [bc]; rfl⟩, ?_, ?_,
        ⟨_, by simp only [bc]; rfl⟩, ⟨_, by simp only [bc]; rfl⟩, ?_, ⟨_, by simp only [bc]; rfl⟩⟩
      all_goals simp only [bc, hs, he, ha, ho, outOf, optSpotV, spotV, lackOf]
    · go
      opR e6
      go
      opR e7
      go
      opR e8
      go
      returns hz, ⟨rfl, rfl, rfl, by grows, z, rfl, ?_, rfl⟩
      refine ⟨?_, ?_, ⟨_, by simp only [bc]; rfl⟩, ?_, ?_, ⟨_, by simp only [bc]; rfl⟩, ?_, ?_,
        ⟨_, by simp only [bc]; rfl⟩, ⟨_, by simp only [bc]; rfl⟩, ?_, ⟨_, by simp only [bc]; rfl⟩⟩
      all_goals simp only [bc, hs, he, ha, ho, outOf, optSpotV, spotV, lackOf]

end BCRun
