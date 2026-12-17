import Fixture.Steps
import Fixture.Bridge
set_option autoImplicit false

/-!
The results that the controller shows during one epoch of the fixed client (`hostOuts`) and
their network projection (`visible_trips`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch Host.HashBridge
open WC (Tape)

/-- The frame pair of the honest send of word x under root n of an epoch with seed s. -/
abbrev fr (s : Bytes) (n : Nat) (x : Bytes) : Bytes × Bytes :=
  Spec.frames C6 (slice s 1040 2144) (slice s (2144+16*(n-8)) (2144+16*(n-8)+16)) n x

def ackOf (n : Nat) (x : Bytes) : Bytes := word n ++ (Spec.cut (slice x 0 1088)).ack

def tripOuts (s : Bytes) (n : Nat) (x : Bytes) : List (Option Shown) :=
  [some (.frames [(fr s n x).1,(fr s n x).2]),some (.reply (some (ackOf n x))),some (.verdict true)]

/-- What the controller shows during one epoch of the fixed client. -/
def hostOuts (e : Nat) (s x0 x1 x2 x3 x4 x5 : Bytes) : List (Option Shown) :=
  [none] ++ tripOuts s 8 x0 ++ tripOuts s 9 x1 ++ tripOuts s 10 x2 ++ tripOuts s 11 x3 ++
    tripOuts s 12 x4 ++ tripOuts s 13 x5 ++ [some (.batch (batchAt e x4 x5))] ++
    (if e < 3 then [some (.document (tick s (24+e) (Spec.cut (slice x3 0 1088)).chunk)),some (.epoch (e+1))]
      else [none,none]) ++ [none]

theorem visible_trips (s : Bytes) (v0 v1 v2 v3 v4 v5 : Draw) (key : Receiver.Bytes)
    (m0 m1 m2 m3 m4 m5 : T) :
    visibleLog false (tripOuts s 8 (bytes 2192 v0) ++ tripOuts s 9 (bytes 2192 v1) ++
      tripOuts s 10 (bytes 2192 v2) ++ tripOuts s 11 (bytes 2192 v3) ++ tripOuts s 12 (bytes 2192 v4) ++
      tripOuts s 13 (bytes 2192 v5)) =
    weave (Fixture.heads 8 (sh6 v0 v1 v2 v3 v4 v5)) (observeReplies (book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5)) := by
  simp only [tripOuts,fr,ackOf,visibleLog,project,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,
    Host.Transfer.route,host_frame,host_answer]
  rfl

theorem ticket_bridge (k : Full) (good : Good k) (roots : Roots k) (e : Nat) (he : e < 3)
    (v0 v1 v2 v3 : Draw) (Y : Log) (hY : Fixture.number Y = e) :
    Notice.ticket (tick (Host.Transfer.pack k) (24+e) (Spec.cut (slice (bytes 2192 v3) 0 1088)).chunk) =
      document (Fixture.specimen.labels Y) k.1 (blk (Host.Dispatch.raw v0)) (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2)) (blk (Host.Dispatch.raw v3)) := by
  let dev := freshDevice (Host.Transfer.pack k) (24+e) e 24 24 20 4 .alice none
  have dk : dev.dataKey = octets k.1 := (boot_core k good roots (24+e) e 24 24 20 4 .alice none).2.1
  have fit : dev.label + 1 < 2^64 := by show 24 + e + 1 < 2^64; omega
  have t := (documents_eq dev k.1 good.1 dk fit (blk (Host.Dispatch.raw v0)) (blk (Host.Dispatch.raw v1)) (blk (Host.Dispatch.raw v2)) (blk (Host.Dispatch.raw v3))).1
  have lab : labelsFor dev = Fixture.specimen.labels Y := by
    show (⟨BitVec.ofNat 64 (24+e),BitVec.ofNat 64 (24+e+1)⟩ : Labels) =
      ⟨BitVec.ofNat 64 (24 + Fixture.number Y),BitVec.ofNat 64 (25 + Fixture.number Y)⟩
    rw [hY]; congr 2; omega
  rw [lab,← host_chunk] at t
  unfold document
  rw [← t]
  rfl

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
