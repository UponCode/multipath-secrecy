import RiskLimit

set_option autoImplicit false

namespace Retry.Renewal.Post
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

variable {r : Nat}

open Ledger (Book Entry record reply Chunk)

open Returns (Batch Cache remaining turn feed names Frontier)
variable {label : Bytes} {start : Cache d w}

open Ledger (draws Coins redraw)

/-!
# Executable two-route schedules
All frames in this module are deterministic fixtures. In particular
the public checks never attempt to infer a receiver secret.
-/

def pairBatch (hl : label.length = 8) (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31)
    (a : Body d w) (ed : Edit (Wd d w)) (auth : Pad w) :
    Two.Duo d w label [] j where
  bytes := [Ledger.Demo.wirePart label j 0 a]
  pending := [(j,[some a,none])]
  last := ⟨true,a,ed,auth⟩
  scan := by
    have e : (parseEnvelope d w 1 label (Ledger.Demo.wirePart label j 0 a)).frame? =
        some (⟨j,0,a⟩ : Frames.Frame (Body d w)) := by
      unfold Ledger.Demo.wirePart
      rw [parse_encode label (⟨j,0,a⟩ : Frames.Frame (Body d w)) hl lo (by
        change j < 2^32; omega) (show 0 < 2 by decide) (show 0 < 256 by decide)]
      rfl
    simp [Two.prepare,e,offer,complete,slotsOf,tapeOf,Frames.pairUp,fill,List.replicate]
  ready := by simp [slotsOf,Two.waiting]

def outbound (hl : label.length = 8) (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31)
    (a : Body d w) (delta : Pad w) (send : Option Bytes → Ballot w) :
    Move d w 1 label [] j where
  own := true
  batch u := .duo (pairBatch hl j lo hi a (.shift a.1) (u ^^^ a.2 ^^^ delta))
  fixed := by simp
  answer _ ack := send ack

def unsolicited (hl : label.length = 8) (j : Nat) (lo : 8 ≤ j) (hi : j < 2^31)
    (auth : Pad w) : Move d w 1 label [] j where
  own := false
  batch _ := .duo (pairBatch hl j lo hi (0,0) (.overwrite 0) auth)
  fixed := fun _ => ⟨0,rfl⟩
  answer _ _ _ := none

def echoAt (i : Nat) (ack : Option Bytes) : Ballot w :=
  fun j => if i = j then Ledger.Demo.forward w ack else none

/-- Root 8 is still unconfirmed when Bob processes an unsolicited 16.
After a separate root 9, Alice can use 17 if the old ACK was delivered. -/
def stagger (hl : label.length = 8) (a b c : Body d w) (auth : Pad w)
    (release : Bool) : Net d w 1 label [] 4 :=
  Net.step (b := []) 8 (outbound hl 8 (by decide) (by decide) a 0 (fun _ _ => none)) fun _ old => by
    change Net d w 1 label [] 3
    exact Net.step (b := []) 16
      (unsolicited (d := d) hl 16 (by decide) (by decide) auth) fun _ _ => by
      change Net d w 1 label [] 2
      exact Net.step (b := []) 9 (outbound hl 9 (by decide) (by decide) b 0 (fun ack j =>
        if j = 8 ∧ release then Ledger.Demo.forward w old else echoAt 9 ack j)) fun _ _ => by
          change Net d w 1 label [] 1
          exact Net.step (b := []) 17 (outbound hl 17 (by decide) (by decide) c 0 (echoAt 17))
            fun _ _ => .done

/-- Rejected 8, then 9. The candidate for 8 copies the low bytes
of the later confirmation for 9, unless a first answer already closed 8. -/
def postponed (hl : label.length = 8) (a b : Body d w)
    (firstAnswer : Option (Pad w)) : Net d w 1 label [] 2 :=
  Net.step (b := []) 8 (outbound hl 8 (by decide) (by decide) a 1
    (fun _ j => if j = 8 then firstAnswer else none)) fun _ _ => by
      change Net d w 1 label [] 1
      exact Net.step (b := []) 9 (outbound hl 9 (by decide) (by decide) b 0
        (fun ack j => if j = 8 then Ledger.Demo.forward w ack else echoAt 9 ack j))
          fun _ _ => .done

def tinyFork (claim : Pad 1) (release : Bool) : Net 1 1 1 testLabel [] 4 :=
  stagger rfl (2,5) (3,4) (5,6) claim release

def sampleFour : Tape (Raw 1 1) 4 :=
  .cons (assemble 23 17 18) (.cons 0
    (.cons (assemble 44 11 12) (.cons (assemble 42 21 22) .nil)))

def tinyReal (claim : Pad 1) (release : Bool) (cap : Option Nat) :=
  real tinyHash ⟨cap,true⟩ (tinyFork claim release) testStock sampleFour

theorem orphan_denied :
    let v := tinyReal 0 true none
    v.1.length = 4 ∧ v.1[1]?.map Prod.snd = some none ∧
      maskOf v.2.2 16 = none ∧ maskOf v.2.2 17 = none ∧ maskOf v.2.2 34 = some 21 ∧
      v.2.1.map Option.isSome = [true,false,true,true] ∧
      broken (tinyFork 0 true) v = false ∧
      (tinyReal 0 false none).1.length = 3 ∧ (tinyReal 0 true (some 2)).1.length = 2 := by
  decide +kernel

/-- Deliberately forced success on a degenerate tiny hash. -/
theorem orphan_detected :
    let v := tinyReal 17 true none
    broken (tinyFork 17 true) v = true ∧ maskOf v.2.2 32 = some 0 := by decide +kernel

def lateExample (answer : Option (Pad 1)) (laterToken : Head 1 1) :=
  let p : Net 1 1 1 testLabel [] 2 := postponed rfl (2,3) (4,5) answer
  let xs := Tape.cons (assemble 23 17 18) (.cons (assemble laterToken 9 10) .nil)
  broken p (real tinyHash ⟨none,true⟩ p testStock xs)

theorem future_matters :
    lateExample none 23 = true ∧ lateExample none 22 = false ∧
    lateExample (some 22) 23 = false := by decide +kernel

theorem profile_size :
    Wd 1024 16 = 8704 ∧ 8*16 = 128 ∧ 1024+4*16 = 1088 ∧
    1024+16+1104+8*16 = 2272 ∧
    quota ⟨some 7,true⟩ 4 1000 = 3 ∧ quota ⟨some 7,false⟩ 7 1000 = 0 := by decide

end Retry.Renewal.Post
