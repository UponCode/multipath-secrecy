import FreshWire

set_option autoImplicit false

namespace Retry.Renewal.Live
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk)
open Post (Slot Move publicTag gate act stamp chosen solo_fixed vote allowed privateRow Aligned
  align_gate align_next stage retained feed remaining segment_exact Rule strike later Ballot Pay
  localPay remotePay credited tl no_unbacked PairView quota overhead wideHash wide_xu)
open Returns (Cache names Frontier)
variable {d w m r : Nat} {K : Type}
variable {label : Bytes} {start : Cache d w}

/-!
# Applications of online feedback
The two-step adapter consumes a payload at root 8 and a distinct grant
carrier at 9. Each immediate ACK is forwarded. The next network policy
may depend on both the encrypted control packet and the 32 keys. This
models a successful grant path. The receiver's grant parser, altered
grants and the persistence of an endpoint are separate obligations.
-/
open Post (outbound echoAt keysOf Parts openShare)

abbrev Grant := KeyUse.Packet 8192 128
abbrev ControlHash := BitVec 8192 → BitVec 128
abbrev GrantView := Option (Parts × Grant)

def present (h : ControlHash) (text : BitVec 8192) (a b : Entry 1024 16) : GrantView := do
  let (_,payload) ← a
  let (_,carrier) ← b
  return (keysOf payload, KeyUse.sealPacket h carrier text)

theorem grant_roundtrip (h : ControlHash) (text : BitVec 8192)
    (x y : Chunk 1024 16) (ax ay : Bytes) :
    (present h text (some (ax,x)) (some (ay,y))).map
      (fun z => (Post.order z.1).length = 32 ∧ KeyUse.openPacket h y z.2 = some text) =
    some True := by
  simp [present,Post.parts_count,KeyUse.open_seal]

def grantThen (hl : label.length = 8) (h : ControlHash) (text : BitVec 8192)
    (first second : BitVec 8832) (next : GrantView → Wide label r) : Wide label (r+2) :=
  .step 8 (send hl 8 (by decide) (by decide) first (echoAt 8)) fun _ a => by
    change Wide label (r+1)
    exact .step 9 (send hl 9 (by decide) (by decide) second (echoAt 9)) fun _ b => by
      change Wide label r
      exact next (present h text a b)

theorem grant_feedback (hl : label.length = 8) (h : ControlHash) (text : BitVec 8192)
    (first second : BitVec 8832) (next : GrantView → Wide label r)
    (cfg : Config) (c : Nat) (T : Post.Test Bytes 1024 16) (a b : Bool) :
    let net := grantThen hl h text first second next
    let value := online (byteKeys 1104) wideHash cfg net c T
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 (r+2)).length * (2 *
        overhead 1024 16 (r+2) (byteKeys 1104).length (quota cfg c (r+2))) :=
  wide_online _ _ _ hl T a b

/-- An absent receiver mask costs a strict check and changes no other
receiver state. The continuation is arbitrary. No sender-side comparison
or probabilistic continuation beyond a stale sending is inferred here. -/
theorem missing_then {i : Nat} (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2^31)
    (H : Hash d w) (cfg : Config) (s : State w)
    (g : Post.Segment d w label start i m) (x : Raw d w)
    (room : atLimit cfg s.checks = false) (gone : maskOf s.masks i = none)
    {α : Type} (next : Outcome d w → Cache d w → State w → α) :
    let z := window m H cfg label start s (feed g x)
    next z.outcome z.buffer z.state =
      next (.complete i .noMask) (remaining g)
        ⟨s.masks, if cfg.strict then count s.checks else s.checks⟩ := by
  rw [segment_exact H cfg s g x hl lo hi]
  simp only [execute,wire,hi,ite_true,decide_noMask H cfg s i ((Post.content g).body x) hi (by simp [room]) gone]

/-- A small executable witness. The first payload chooses which root to use
next. An offset must change that choice, not just the printed transcript. -/
def branching : Net 1 1 1 testLabel [] 2 :=
  .step 8 (outbound rfl 8 (by decide) (by decide) (0,0) 0 (echoAt 8)) fun _ a => by
    change Net 1 1 1 testLabel [] 1
    exact if a.map Prod.snd = some 0 then
      .step 9 (outbound rfl 9 (by decide) (by decide) (0,0) 0 (echoAt 9)) fun _ _ => .done
    else
      .step 10 (outbound rfl 10 (by decide) (by decide) (0,0) 0 (echoAt 10)) fun _ _ => .done

def branchTest (offset : Chunk 1 1) :=
  let f := fun i : Nat => if i = 0 then offset else 0
  let result := real tinyHash ⟨none,true⟩ (steerNet branching f) testStock
    (.cons (assemble 23 17 18) (.cons 0 .nil))
  let v := exhibit f result
  ((logOf branching v.1).map (·.id),v.2.1)

theorem changes_future :
    branchTest 0 = ([8,9],[some 0,some 0]) ∧
    branchTest 1 = ([8,10],[some 1,some 0]) := by decide +kernel

end Retry.Renewal.Live
