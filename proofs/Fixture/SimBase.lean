import Fixture.BootF
import Fixture.Outs
set_option autoImplicit false

/-!
The invariant `Inv` at a live epoch boundary of the fixed client, the stop condition `Quiet`,
and their start (`inv_init`) and silence (`quiet_silent`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch Host.HashBridge
open WC (Tape)

theorem pool_eight (ps : MS) (h : ps.map Prod.fst = Octet.up) :
    ∃ m0 m1 m2 m3 m4 m5 m6 m7 : T,
      ps = [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)] := by
  match ps, h with
  | [(a0,m0),(a1,m1),(a2,m2),(a3,m3),(a4,m4),(a5,m5),(a6,m6),(a7,m7)], h =>
    simp only [Octet.up,List.map_cons,List.map_nil,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,-⟩ := h
    exact ⟨m0,m1,m2,m3,m4,m5,m6,m7,rfl⟩

theorem pack_length (k : Full) (good : Good k) (roots : Roots k) : (Host.Transfer.pack k).length = 2272 := by
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,e⟩ := pool_eight k.2.2 roots
  simp [Host.Transfer.pack,Host.Transfer.packedPool,Host.Transfer.wire,e,good.1,good.2,
      Retry.Receiver.toBytes_length]

/-- Epoch boundaries of the fixed client, by epoch. -/
def startSnap : Nat → Bytes → Snap
  | 0, s => boot s
  | 1, s => bound 1 s 673 705 674 706 33 [(0,12),(0,13)]
  | 2, s => bound 2 s 1409 1441 1410 1442 769 [(1,12),(1,13),(0,12),(0,13)]
  | _, s => bound 3 s 2145 2177 2146 2178 1505 [(2,12),(2,13),(1,12),(1,13),(0,12),(0,13)]

/-- The invariant at a live epoch boundary of the fixed client: the key is in the support,
the process is described by the boundary of its epoch, and the observed log holds one ticket
per completed epoch. -/
def Inv (k : Full) (q : Cursor) : Prop :=
  ∃ e, e ≤ 3 ∧ Good k ∧ Roots k ∧ q.halted = false ∧ q.shown.length = 23*e ∧
    Fixture.number (observation Fixture.system q) = e ∧
    Desc e (startSnap e (Host.Transfer.pack k)) q.proc ∧ FarC e q.proc

/-- After the fourth epoch the fixed client issues no command. -/
def Quiet (q : Cursor) : Prop := 92 ≤ q.shown.length

theorem sys_d : Fixture.system.d = Fixture.fixed := rfl
theorem sys_order : Fixture.system.order = Fixture.slots := rfl
theorem sys_b : Fixture.system.b = Fixture.boot := rfl

/-- The invariant holds before the first command, for every key of the support. -/
theorem inv_init (k : Full) (hk : k ∈ fullKeys) : Inv k (initial Fixture.system k) := by
  have good := support_full k hk
  have roots := root_support k hk
  obtain ⟨d,f⟩ := boot_ok (Host.Transfer.pack k) (pack_length k good roots)
  have hp : (initial Fixture.system k).proc =
      Execution.Boot.process (withSeed Fixture.boot (Host.Transfer.pack k)) := by
    unfold initial; rw [sys_b]
  have hs : (initial Fixture.system k).shown = [] := rfl
  have hn : Fixture.number (observation Fixture.system (initial Fixture.system k)) = 0 := by
    unfold observation; rw [hs]; rfl
  refine ⟨0,by decide,good,roots,rfl,by rw [hs]; rfl,hn,?_,?_⟩
  · rw [hp]; exact d
  · rw [hp]; exact f

/-- After the fourth epoch, further bundles change neither the state nor the network log. -/
theorem quiet_silent (q : Cursor) (hq : Quiet q) (c : Coins 6 0) :
    Quiet (epoch Fixture.system q c) ∧ observation Fixture.system (epoch Fixture.system q c) =
      observation Fixture.system q := by
  have e := Fixture.no_restart q hq (distribute Fixture.slots (wordsOf c.1) (wordsOf c.2.1))
  unfold Quiet epoch observation
  rw [sys_d,sys_order,e]
  exact ⟨hq,rfl⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
