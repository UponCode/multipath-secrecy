import Fixture.SimBase
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch Host.HashBridge
open WC (Tape)

/-! The step field of the simulation, reduced to one statement about each host epoch.
`HostRun e` is proved separately for e = 0, 1, 2, 3 by evaluation of the controller. -/

/-- The seed of the next epoch, as the host computes it from blocks 8, 9 and 10. -/
def nextSeed (x0 x1 x2 : Bytes) : Bytes :=
  C6.secret (Spec.pads (Spec.cut (slice x0 0 1088)).chunk (Spec.cut (slice x1 0 1088)).chunk
    (Spec.cut (slice x2 0 1088)).chunk)

/-- One epoch of the fixed client on the host: from the boundary of epoch e, the six words
give the outputs `hostOuts`, and before the last epoch the next boundary. -/
def HostRun (e : Nat) : Prop :=
  ∀ (seed x0 x1 x2 x3 x4 x5 : Bytes), seed.length = 2272 → x0.length = 2192 → x1.length = 2192 →
    x2.length = 2192 → x3.length = 2192 → x4.length = 2192 → x5.length = 2192 →
    ∀ (p : Process) (pre : List (Option Shown)), pre.length = 23*e →
    Desc e (startSnap e seed) p → FarC e p →
    ∃ p', Dispatch.advance Dispatch.Fixture.fixed ⟨p,pre,false⟩
        (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) =
        ⟨p',pre ++ hostOuts e seed x0 x1 x2 x3 x4 x5,false⟩ ∧
      (e < 3 → Desc (e+1) (startSnap (e+1) (nextSeed x0 x1 x2)) p' ∧ FarC (e+1) p')

theorem number_append (x y : Log) : Fixture.number (x ++ y) = Fixture.number x + Fixture.number y := by
  simp [Fixture.number,List.filter_append]

theorem coins_six (c : Coins 6 0) :
    ∃ v0 v1 v2 v3 v4 v5 : Draw, ∃ zs : Ledger.Coins 1024 16 6, c = (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) := by
  obtain ⟨a,b,zs⟩ := c
  match a, b with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 .nil))))), .nil =>
    exact ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩

theorem words_six (v0 v1 v2 v3 v4 v5 : Draw) :
    wordsOf (k := 6) (tape6 v0 v1 v2 v3 v4 v5) =
      [bytes 2192 v0,bytes 2192 v1,bytes 2192 v2,bytes 2192 v3,bytes 2192 v4,bytes 2192 v5] := rfl

theorem words_nil : wordsOf (k := 0) (.nil : Lifetime.Input 0) = [] := rfl

theorem sys_right : Fixture.system.d.right = false := rfl

theorem next_seed (v0 v1 v2 : Draw) :
    nextSeed (bytes 2192 v0) (bytes 2192 v1) (bytes 2192 v2) =
      Host.Transfer.pack (heirKey (blk (Host.Dispatch.raw v0)) (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2))) := by
  have h := (Fixture.handoff (bytes 2192 v0) (bytes 2192 v1) (bytes 2192 v2)
    (bytes_len _ _) (bytes_len _ _) (bytes_len _ _)).2
  rw [blk_val,blk_val,blk_val,← h,Execution.crypto_eq]
  simp only [nextSeed,Fixture.mat,slice,List.drop_zero,Nat.sub_zero]

theorem trips_number (s : Bytes) (x0 x1 x2 x3 x4 x5 : Bytes) :
    Fixture.number (visibleLog false (tripOuts s 8 x0 ++ tripOuts s 9 x1 ++ tripOuts s 10 x2 ++
      tripOuts s 11 x3 ++ tripOuts s 12 x4 ++ tripOuts s 13 x5)) = 0 := by
  rfl

theorem proj_none : project false none = none := rfl
theorem proj_batch (b : Batch) : project false (some (.batch b)) = none := rfl
theorem proj_epoch (n : Nat) : project false (some (.epoch n)) = none := rfl
theorem proj_doc (a : Bytes) : project false (some (.document a)) = some (.ticket a) := rfl

theorem visible_outs (e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) :
    visibleLog false (hostOuts e s x0 x1 x2 x3 x4 x5) =
      visibleLog false (tripOuts s 8 x0 ++ tripOuts s 9 x1 ++ tripOuts s 10 x2 ++
        tripOuts s 11 x3 ++ tripOuts s 12 x4 ++ tripOuts s 13 x5) ++
      (if e < 3 then [Notice.ticket (tick s (24+e) (Spec.cut (slice x3 0 1088)).chunk)] else []) := by
  by_cases he : e < 3 <;>
  simp only [hostOuts,he,↓reduceIte,visibleLog,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,
    proj_none,proj_batch,proj_epoch,proj_doc,List.append_assoc,List.nil_append,List.append_nil]

theorem outs_length (e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) :
    (hostOuts e s x0 x1 x2 x3 x4 x5).length = 23 := by
  by_cases he : e < 3 <;> simp [hostOuts,tripOuts,he]

/-- From the invariant at the boundary of epoch `e`, one epoch of the host reaches the next
boundary (or the stop after the last epoch) with the network log of `hostOuts`. -/
theorem host_side (run : ∀ e, e ≤ 3 → HostRun e) (e : Nat) (le : e ≤ 3) (k : Full) (good : Good k)
    (roots : Roots k) (p : Process) (pre : List (Option Shown)) (hlen : pre.length = 23*e)
    (d : Desc e (startSnap e (Host.Transfer.pack k)) p) (f : FarC e p)
    (v0 v1 v2 v3 v4 v5 : Draw) (zs : Ledger.Coins 1024 16 6) :
    ∃ p', epoch Fixture.system ⟨p,pre,false⟩ (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        ⟨p',pre ++ hostOuts e (Host.Transfer.pack k) (bytes 2192 v0) (bytes 2192 v1) (bytes 2192 v2)
          (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5),false⟩ ∧
      (e < 3 → Desc (e+1) (startSnap (e+1) (Host.Transfer.pack (heirKey (blk (Host.Dispatch.raw v0))
        (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2))))) p' ∧ FarC (e+1) p') := by
  obtain ⟨p',adv,nxt⟩ := run e le (Host.Transfer.pack k) (bytes 2192 v0) (bytes 2192 v1)
      (bytes 2192 v2)
    (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5) (pack_length k good roots) (bytes_len _ _)
        (bytes_len _ _)
    (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) (bytes_len _ _) p pre hlen d f
  refine ⟨p',?_,?_⟩
  · unfold epoch
    rw [sys_d,sys_order,words_six,words_nil,adv]
  · rw [← next_seed]; exact nxt

/-- What the observer sees after one host epoch, in the game's terms. -/
theorem host_view (e : Nat) (k : Full) (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T)
    (p' : Process) (pre : List (Option Shown)) (v0 v1 v2 v3 v4 v5 : Draw) :
    observation Fixture.system ⟨p',
        pre ++ hostOuts e (Host.Transfer.pack k) (bytes 2192 v0) (bytes 2192 v1)
        (bytes 2192 v2) (bytes 2192 v3) (bytes 2192 v4) (bytes 2192 v5),false⟩ =
      gameLog (visibleLog false pre) key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5 ++
        (if e < 3 then [Notice.ticket (tick (Host.Transfer.pack k) (24+e)
          (Spec.cut (slice (bytes 2192 v3) 0 1088)).chunk)] else []) := by
  unfold observation
  simp only [sys_right,visibleLog,List.filterMap_append]
  rw [← visibleLog,← visibleLog,visible_outs,gameLog,← visible_trips _ v0 v1 v2 v3 v4 v5 key m0 m1 m2 m3 m4 m5]
  exact (List.append_assoc _ _ _).symm

theorem game_number (x : Log) (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T)
    (v0 v1 v2 v3 v4 v5 : Draw) :
    Fixture.number (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) = Fixture.number x := by
  rw [gameLog,← visible_trips (Host.Transfer.pack ([],[],[])) v0 v1 v2 v3 v4 v5 key m0 m1 m2 m3 m4 m5,
    number_append,trips_number,Nat.add_zero]

/-- `Inv` and `Quiet` form a simulation of the fixed client, provided each host epoch behaves
as `HostRun` states. -/
theorem fixture_sim (run : ∀ e, e ≤ 3 → HostRun e) : Simulation Fixture.system Inv Quiet := by
  refine ⟨inv_init,fun q hq c _ => quiet_silent q hq c,?_⟩
  intro k q hq c _
  generalize hem : emit Fixture.system.cfg Fixture.system.p Fixture.system.f (observation Fixture.system q) k c = r
  obtain ⟨e,le,good,roots,hlt,hlen,hnum,d,f⟩ := hq
  obtain ⟨v0,v1,v2,v3,v4,v5,zs,rfl⟩ := coins_six c
  obtain ⟨p,pre,halted⟩ := q
  simp only at hlt hlen d f
  subst hlt
  refine Exists.elim (host_side run e le k good roots p pre hlen d f v0 v1 v2 v3 v4 v5 zs) (fun p' h => ?_)
  rw [h.1]
  have nxt := h.2
  obtain ⟨dk,key,pool⟩ := k
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,hpool⟩ := pool_eight pool roots
  have view := host_view e (dk,key,pool) key m0 m1 m2 m3 m4 m5 p' pre v0 v1 v2 v3 v4 v5
  have hY := game_number (observation Fixture.system ⟨p,pre,false⟩) key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
  rw [hnum] at hY
  have hx : observation Fixture.system ⟨p,pre,false⟩ = visibleLog false pre := rfl
  subst hpool
  rcases emit_epoch dk key good.1 good.2 m0 m1 m2 m3 m4 m5 m6 m7 (observation Fixture.system ⟨p,pre,
      false⟩)
    v0 v1 v2 v3 v4 v5 zs with none | some
  · rw [hem] at none; subst none; trivial
  · rw [hem,hY] at some; subst some
    by_cases he : e < 3
    · simp only [he,↓reduceIte]
      obtain ⟨d',f'⟩ := nxt he
      refine ⟨⟨e+1,by omega,unpack_good _,heir_roots _ _ _,rfl,?_,?_,d',f'⟩,?_⟩
      · simp only [List.length_append,hlen,outs_length]; omega
      · rw [view,← hx]
        simp only [he,↓reduceIte]
        rw [number_append,hY]
        rfl
      · rw [view,hx]
        simp only [he,↓reduceIte]
        rw [ticket_bridge (dk,key,_) good roots e he v0 v1 v2 v3 _ (hx ▸ hY)]
    · simp only [he,↓reduceIte]
      refine ⟨?_,?_⟩
      · show 92 ≤ (pre ++ _).length
        simp only [List.length_append,hlen,outs_length]; omega
      · rw [view,hx]; simp only [he,↓reduceIte,List.append_nil]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
