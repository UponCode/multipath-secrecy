import Epochs

set_option autoImplicit false

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime

open KeyGrowth (joinKey outOf padOf outOf_joinKey padOf_joinKey mass_split)

abbrev Seed := Bytes × Pool 16
def seeds := pairs (byteKeys 1104) (stocks 16 Octet.up)

/-- Most significant pad first, in the order of the initial names. -/
def roots : (ns : List Nat) → BitVec (128 * ns.length) → Pool 16
  | [], _ => []
  | i::ns, x =>
    let u : BitVec (128 + 128 * ns.length) :=
      x.cast (by rw [List.length_cons,Nat.mul_succ,Nat.add_comm])
    (i,outOf u)::roots ns (padOf u)

theorem root_sum (ns : List Nat) (F : Pool 16 → Nat) :
    mass (words (128*ns.length)) (fun x => F (roots ns x)) =
      mass (stocks 16 ns) F := by
  induction ns generalizing F with
  | nil => simp [roots,mass_const,WC.words_length,stocks]; rfl
  | cons i ns ih =>
    have eq : 128 * (i::ns).length = 128 + 128 * ns.length := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    have castSum (a b : Nat) (e : a = b) (f : BitVec b → Nat) :
        mass (words a) (fun x => f (x.cast e)) = mass (words b) f := by subst b; rfl
    rw [stock_sum]
    simp only [roots]
    rw [castSum _ _ eq (fun u => F ((i,outOf u)::roots ns (padOf u))),mass_split]
    simp only [outOf_joinKey,padOf_joinKey]
    apply mass_congr; intro a
    exact ih (fun p => F ((i,a)::p))

def decode (z : BitVec (8832 + 1024)) : Seed :=
  (toBytes 1104 (outOf z),roots Octet.up (padOf (g := 8832) (w := 1024) z))

theorem decode_sum (F : Seed → Nat) :
    mass (words (8832+1024)) (fun x => F (decode x)) = mass seeds F := by
  rw [mass_split,seeds,mass_pairs,byteKeys,mass_map]
  simp only [decode,outOf_joinKey,padOf_joinKey]
  apply mass_congr; intro a
  exact root_sum Octet.up (fun p => F (toBytes 1104 a,p))

abbrev Block := Chunk 1024 16
abbrev blocks := words (8*1024+8*16)

/-- Three whole blocks, excluding their tag pads. Skip the 1040-byte data key.
Use the following 1104 bytes and eight 16-byte roots. Leave 800 bytes unused. -/
def cut (_ b c : Block) : Seed :=
  let middle := padOf (g := 128) (w := 8064) (outOf (g := 8192) (w := 128) b)
  let last := outOf (g := 1792) (w := 6400) (outOf (g := 8192) (w := 128) c)
  decode (joinKey (g := 8064) (w := 1792) middle last)

def sample3 (F : Seed → Nat) :=
  mass blocks fun x => mass blocks fun y => mass blocks fun z => F (cut x y z)


theorem combine {a b c d t : Nat} (F : BitVec (b+c) → Nat) :
    mass (words ((a+b)+t)) (fun y => mass (words ((c+d)+t)) (fun z =>
      F (joinKey (padOf (outOf y)) (outOf (outOf z))))) =
    (words a).length * ((words t).length * ((words d).length *
      ((words t).length * mass (words (b+c)) F))) := by
  rw [mass_split, mass_split]
  simp only [mass_split (g := c+d) (w := t),mass_split (g := c) (w := d),
    outOf_joinKey,padOf_joinKey,mass_const,mass_scale_left]
  rw [mass_split (g := b) (w := c)]

theorem sliced (F : Seed → Nat) :
    sample3 F =
    blocks.length * ((words 128).length * ((words 128).length *
      ((words 6400).length * ((words 128).length * mass seeds F)))) := by
  unfold sample3 cut
  rw [mass_const,← decode_sum]
  exact congrArg (blocks.length * ·) (combine (a := 128) (b := 8064) (c := 1792)
    (d := 6400) (t := 128) (fun v => F (decode v)))

theorem uniform_cut (F : Seed → Nat) :
    seeds.length * sample3 F = blocks.length ^ 3 * mass seeds F := by
  have e := sliced (fun _ => 1)
  simp only [sample3,mass_const,Nat.mul_one] at e
  have aux (b u v k z : Nat) (h : b * (b * b) = b * (u * (u * (v * (u * k))))) :
      k * (b * (u * (u * (v * (u * z))))) = b^3 * z := by
    rw [show b ^ 3 = b * (b * b) by simp [Nat.pow_succ,Nat.mul_assoc],h]
    ac_rfl
  rw [sliced]
  exact aux _ _ _ _ _ e

end Lifetime
end Retry.Renewal.Onward
