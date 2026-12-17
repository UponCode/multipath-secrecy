import FreshOutputs

set_option autoImplicit false

namespace Retry.Renewal.Ledger
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}


variable {r : Nat}

open Returns
namespace Demo

def wirePart (label : Bytes) (i j : Nat) (v : Body d w) : Nat × Bytes :=
  (j,encodeEnvelope d w label ⟨i,j,v⟩)

theorem readPart (label : Bytes) (hl : label.length = 8) (i j : Nat) (v : Body d w)
    (lo : 8 ≤ i) (hi : i < 2^31) (hr : j < 3) :
    (parseEnvelope d w 2 label (wirePart label i j v)).frame? =
      some (⟨i,j,v⟩ : Frames.Frame (Body d w)) := by
  unfold wirePart
  rw [parse_encode label (⟨i,j,v⟩ : Frames.Frame (Body d w)) hl lo
    (show i < 2^32 by omega) hr (show j < 256 by omega)]
  rfl

def forward (w : Nat) (ack : Option Bytes) : Option (Pad w) :=
  ack.map (fun bs => ofBytes (8*w) (bs.drop 4))

theorem forwarded (i : Nat) (x : Raw d w) :
    forward w (some (legitimate i x).2) = some (token x) := by
  have e : (legitimate i x).2 = bigBytes 4 i ++ toBytes w (token x) := rfl
  rw [e]
  have eq : (bigBytes 4 i ++ toBytes w (token x)).drop 4 = toBytes w (token x) := by
    simp [bigBytes_length]
  simp [forward,eq,ofBytes_toBytes w _ rfl]

def ending (a b : Body d w) (u : Pad w) (back : Option Bytes → Option (Pad w)) :
    Finish d w :=
  ⟨.right,a,b,.shift (a.1 ^^^ b.1),u ^^^ (a.2 ^^^ b.2),back⟩

theorem intact_end (a b : Body d w) (u : Pad w) (back : Option Bytes → Option (Pad w)) :
    intact (turn (ending a b u back)).action u = true := by
  simp [intact,turn,ending,offset,BitVec.xor_assoc]

variable {label : Bytes}

/-- Arbitrary widths, with route zero of name 16 before either parent share. -/
def parent (hl : label.length = 8) (a b child : Body d w)
    (back : Option Bytes → Option (Pad w)) (u : Pad w) : Batch d w label [] 8 where
  bytes := [wirePart label 16 0 child,wirePart label 8 0 a,wirePart label 8 1 b]
  pending := [(16,[some child,none,none]),(8,[some a,some b,none])]
  last := ending a b u back
  scan := by
    simp only [prepare,readPart label hl 16 0 child (by decide) (by decide) (by decide),
      readPart label hl 8 0 a (by decide) (by decide) (by decide),
      readPart label hl 8 1 b (by decide) (by decide) (by decide)]
    rfl
  ready := rfl

def childStage (hl : label.length = 8) (child other : Body d w)
    (u : Pad w) : Batch d w label [(16,[some child,none,none])] 16 where
  bytes := [wirePart label 16 1 other]
  pending := [(16,[some child,some other,none])]
  last := ending child other u (forward w)
  scan := by
    simp only [prepare,readPart label hl 16 1 other (by decide) (by decide) (by decide)]
    rfl
  ready := rfl

def together (hl : label.length = 8) (a b child other : Body d w)
    (back : Option Bytes → Option (Pad w)) : Flow d w label [] 2 :=
  .step 8 (parent hl a b child back) fun _ _ =>
    .step 16 (childStage hl child other) fun _ _ => .done none

theorem no_guess (hl : label.length = 8) (a b child other : Body d w)
    (back : Option Bytes → Option (Pad w)) (quiet : back none = none) :
    silent (plan (together hl a b child other back) Octet.up) := by
  exact ⟨fun _ => quiet,fun _ _ => ⟨fun _ => rfl,fun _ _ => trivial⟩⟩

/-- Nonempty pilot instance with a verified early prefill. -/
theorem prefill_pilot (hl : label.length = 8) (a b child other : Body 1024 8)
    (cfg : Config) (T : View 1024 8 → Bytes → Bool) (side otherSide : Bool) :
    let P := together hl a b child other (forward 8)
    let value := experiment (byteKeys 1064) pilot3Hash cfg P 0 Octet.up T
    weight * value side ≤ weight * value otherSide + (draws 1024 8 2).length * (2 * factor true 2) :=
  pilot3_replace cfg _ hl 0 T side otherSide true (fun _ => no_guess hl a b child other _ rfl)

def sample (back : Option Bytes → Option (Pad 1)) : Flow 1 1 testLabel [] 2 :=
  together (by rfl) (2,3) (12,4) (9,1) (17,2) back

def showRun (back : Option Bytes → Option (Pad 1)) :=
  capture tinyHash ⟨none,true⟩ (sample back) [] testStock.masks testStock testDraw

theorem parent_child :
    let z := showRun (forward 1)
    z.1.length = 2 ∧ z.2.1 = z.2.2 ∧ maskOf z.2.1 32 = some 21 ∧
      maskOf z.2.1 33 = some 22 ∧ maskOf z.2.1 17 = some 18 ∧
      monitor tinyHash ⟨none,true⟩ false (sample (forward 1)) []
        testStock.masks testStock testDraw = false := by decide +kernel

theorem loss_blocks_child :
    let z := showRun (fun _ => none)
    z.1.length = 1 ∧ maskOf z.2.1 16 = none ∧ maskOf z.2.2 16 = some 17 ∧
      maskOf z.2.1 8 = none ∧ maskOf z.2.2 8 = none ∧
      monitor tinyHash ⟨none,true⟩ false (sample (fun _ => none)) []
        testStock.masks testStock testDraw = false := by decide +kernel

def forged (a : Pad 1) : Flow 1 1 testLabel [] 1 :=
  .step 8 (fun u => parent (by rfl) (2,3) (12,4) (9,1) (fun _ => some a) (u ^^^ 1))
    (fun _ _ => .done none)

def testDrawOne : Tape (Raw 1 1) 1 := .cons (assemble 23 17 18) .nil

theorem false_issue :
    let z := capture tinyHash ⟨none,true⟩ (forged 23) [] testStock.masks testStock testDrawOne
    z.1 = [(0,none)] ∧ maskOf z.2.1 16 = some 17 ∧ maskOf z.2.2 16 = none ∧
      monitor tinyHash ⟨none,true⟩ false (forged 23) [] testStock.masks testStock testDrawOne =
        true ∧
      monitor tinyHash ⟨none,true⟩ false (forged 22) [] testStock.masks testStock testDrawOne =
        false := by decide +kernel

end Demo

end Retry.Renewal.Ledger
