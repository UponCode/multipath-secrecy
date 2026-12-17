import ControlCost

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

namespace Transition
variable {X : Type}
local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))

open KeyGrowth (joinKey outOf padOf outOf_joinKey padOf_joinKey mass_split)

abbrev Hidden := BitVec 5888
abbrev Packed := BitVec (18176+6400)
def unpack (v : BitVec (8320+9856)) : Full :=
  (toBytes 1040 (outOf v),decode (padOf v))

theorem full_sum (F : Full → Nat) :
    mass (words (8320+9856)) (fun x => F (unpack x)) = mass fullKeys F := by
  rw [mass_split,fullKeys,mass_pairs,dataKeys,byteKeys,mass_map]
  simp only [unpack,outOf_joinKey,padOf_joinKey]
  apply mass_congr; intro a
  exact decode_sum (fun s => F (toBytes 1040 a,s))

def bundle (a b c : Block) : Packed :=
  BitVec.cast (show 8192+(8192+8192)=18176+6400 by decide) <|
    joinKey (g := 8192) (w := 8192+8192)
      (outOf (g := 8192) (w := 128) a)
      (joinKey (outOf (g := 8192) (w := 128) b) (outOf (g := 8192) (w := 128) c))

def allFour (F : Block → Block → Block → Block → Nat) :=
  mass blocks fun a => mass blocks fun b => mass blocks fun c => mass blocks (F a b c)

theorem three_pads (d w : Nat) (F : BitVec (d+(d+d)) → Nat) :
    mass (words (d+w)) (fun a => mass (words (d+w)) fun b =>
      mass (words (d+w)) fun c => F (joinKey (outOf a) (joinKey (outOf b) (outOf c)))) =
    (words w).length * ((words w).length * ((words w).length *
      mass (words (d+(d+d))) F)) := by
  simp only [mass_split (g := d) (w := w),outOf_joinKey,mass_const,mass_scale_left]
  rw [mass_split (g := d) (w := d+d)]
  simp only [mass_split (g := d) (w := d)]

theorem material (F : Full → Hidden → Receipt → Nat) :
    mass blocks (fun a => mass blocks fun b => mass blocks fun c =>
      let v := bundle a b c
      F (unpack (outOf v)) (outOf (g := 5888) (w := 512) (padOf v))
        (padOf (g := 5888) (w := 512) (padOf v))) =
    (words 128).length * ((words 128).length * ((words 128).length *
      mass fullKeys (fun s => mass (words 5888) fun h => mass (words 512) (F s h)))) := by
  let f := fun v : Packed => F (unpack (outOf v))
    (outOf (g := 5888) (w := 512) (padOf v)) (padOf (g := 5888) (w := 512) (padOf v))
  have castSum (m n : Nat) (e : m = n) (G : BitVec n → Nat) :
      mass (words m) (fun x => G (x.cast e)) = mass (words n) G := by subst n; rfl
  have eq := show 8192+(8192+8192)=18176+6400 by decide
  refine Eq.trans (three_pads 8192 128 (fun v => f (v.cast eq))) ?_
  rw [castSum _ _ eq f]
  have e : mass (words (18176+6400)) f = mass fullKeys
      (fun s => mass (words 5888) fun h => mass (words 512) (F s h)) := by
    have q (g : BitVec 6400 → Nat) : mass (words 6400) g =
        mass (words 5888) fun x => mass (words 512) fun y => g (joinKey x y) :=
      mass_split (g := 5888) (w := 512) g
    rw [mass_split]
    simp only [f,outOf_joinKey,padOf_joinKey,q]
    exact full_sum (fun s => mass (words 5888) fun h => mass (words 512) (F s h))
  exact congrArg (fun z => (words 128).length * ((words 128).length *
    ((words 128).length * z))) e

/-- The digest may cover both labels, the roles and the entire new secret. -/
abbrev Digest := Full → Hidden → Receipt
def receipt (h : Hidden) (parts : Fin 4 → BitVec 5760) : Receipt :=
  let t := fun i => Toeplitz.hash 128 (keyBits 5887 (toBytes 736 h)) (parts i)
  (t 0 ++ t 1) ++ (t 2 ++ t 3)

def sealed (p : Policy X) (k : Bytes) (d : Block) : Packet :=
  let c := p.text ^^^ outOf (g := 8192) (w := 128) d
  (c, tag (dataHash k) (padOf (g := 8192) (w := 128) d) c)

def send (p : Policy X) (h : Digest) (ref : Bool) (k : Bytes)
    (a b c d : Block) : Result X :=
  let v := bundle a b c
  let s := unpack (outOf v)
  let u := padOf v
  check p ref k s (sealed p k d)
    (h s (outOf (g := 5888) (w := 512) u) ^^^ padOf (g := 5888) (w := 512) u)

def packets := pairs (words 8192) (words 128)

theorem seal_sum (p : Policy X) (k : Bytes) (F : Packet → Nat) :
    mass blocks (fun d => F (sealed p k d)) = mass packets F := by
  have e (g : Block → Nat) : mass blocks g = mass (words 8192) fun c =>
      mass (words 128) fun t => g (joinKey c t) := mass_split (g := 8192) (w := 128) g
  rw [e,packets,mass_pairs]
  simp only [sealed,outOf_joinKey,padOf_joinKey,tag]
  have h (x : Text) := xor_mass (dataHash k x) (fun z => F (x,z))
  rw [mass_congr _ (fun x => h (p.text ^^^ x))]
  exact xor_mass p.text (fun x => mass (words 128) fun z => F (x,z))

def factor3 (u : Nat) := (words 128).length * ((words 128).length * ((words 128).length *
  ((words 5888).length * u)))

theorem normalize (p : Policy X) (h : Digest) (ref : Bool) (F : Result X → Nat) :
    mass dataKeys (fun k => allFour (fun a b c d => F (send p h ref k a b c d))) =
    factor3 (mass packets fun t => mass fullKeys fun s =>
      mass dataKeys fun k => mass (words 512) fun z => F (check p ref k s t z)) := by
  let g := fun k s t z => F (check p ref k s t z)
  have co (k : Bytes) (s : Full) (u : Hidden) :
      mass (words 512) (fun y => mass blocks fun d =>
        g k s (sealed p k d) (h s u ^^^ y)) =
      mass packets (fun t => mass (words 512) (g k s t)) := by
    rw [mass_swap]
    have e (d : Block) := xor_mass (h s u) (g k s (sealed p k d))
    rw [mass_congr _ e]
    exact seal_sum p k (fun t => mass (words 512) (g k s t))
  have fix (k : Bytes) :
      allFour (fun a b c d => F (send p h ref k a b c d)) =
      factor3 (mass packets fun t => mass fullKeys fun s => mass (words 512) (g k s t)) := by
    refine Eq.trans (material (fun s u y =>
      mass blocks fun d => g k s (sealed p k d) (h s u ^^^ y))) ?_
    simp only [co,mass_const,mass_scale_left,factor3]
    rw [mass_swap fullKeys packets]
  rw [mass_congr _ fix]
  simp only [factor3,mass_scale_left]
  rw [mass_swap dataKeys packets]
  have eq (t : Packet) := mass_swap dataKeys fullKeys (fun k s => mass (words 512) (g k s t))
  rw [mass_congr packets eq]

theorem monotone {a b : Nat} (e : a ≤ b) : factor3 a ≤ factor3 b :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)))

theorem carry {u v y z : Nat} (l : u = y) (r : v = z) (m : y ≤ z) : u ≤ v := by
  rw [l,r]; exact m

theorem send_close (p : Policy X) (h : Digest) (a b : Bool) (F : Result X → Bool) :
    mass dataKeys (fun k => allFour (fun i j l d =>
      docScale * flag (F (send p h a k i j l d)))) ≤
    mass dataKeys (fun k => allFour (fun i j l d =>
      docScale * flag (F (send p h b k i j l d)) + docFee)) := by
  refine carry (normalize p h a (fun z => docScale * flag (F z)))
    (normalize p h b (fun z => docScale * flag (F z) + docFee)) ?_
  apply monotone
  apply mass_mono; intro t
  apply mass_mono; intro s
  exact documents p s t a b F

theorem send_fresh (p : Policy X) (h : Digest) (F : Result X → Nat) :
    mass dataKeys (fun k => allFour (fun i j l d =>
      fullKeys.length * F (send p h true k i j l d))) =
    mass dataKeys (fun k => allFour (fun i j l d =>
      mass fullKeys fun s => F (renew s (send p h true k i j l d)))) := by
  refine Eq.trans (normalize p h true (fun z => fullKeys.length * F z)) ?_
  refine Eq.trans ?_ (normalize p h true (fun z => mass fullKeys fun s => F (renew s z))).symm
  apply congrArg factor3
  apply mass_congr; intro t
  have eq (s u : Full) (k : Bytes) (z : Receipt) :
      renew s (check p true k u t z) = check p true k s t z := by
    simp only [check,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ideal]
    split <;> rfl
  simp only [eq,mass_const,mass_scale_left]
  rw [mass_swap fullKeys dataKeys]
  have e (k : Bytes) := mass_swap fullKeys (words 512)
    (fun s z => F (check p true k s t z))
  rw [mass_congr _ e]

end Transition

end Lifetime
end Retry.Renewal.Onward
