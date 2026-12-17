import Lifetime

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

open Post (SplitTape independentDraws)
variable {X : Type} {l : Nat}

/-- Actual 2192-byte input for each processed or lost slot. The third tape is
used only for ideal replacement. Coins for unused slots are harmless padding. -/
abbrev Input (n : Nat) := Tape (BitVec (8*2192)) n
def inputs (n : Nat) := WC.tapes (words (8*2192)) n
abbrev Random (n l : Nat) := Input n × Input l × Ledger.Coins 1024 16 n
def randoms (n l : Nat) := pairs (inputs n) (pairs (inputs l) (draws 1024 16 n))
def shares (n l : Nat) := pairs (independentDraws n) (independentDraws l)

structure Controller (X : Type) (r l : Nat) where
  select : X → SplitTape r × SplitTape l → Session X r
  read : X → Seed → RawTape r → SplitTape r → RawTape l → Lens 8832 l

variable (cfg : Config) (p : Controller X r l) (finish : X → Bool)

def decodeInput (x : X) (k : Seed) (coins : Random r l) :
    (SplitTape r × SplitTape l) × Dice r l :=
  let z := Post.separate (g := 8704) (t := 8832) coins.1
  let u := Post.separate (g := 8704) (t := 8832) coins.2.1
  ((z.2,expose (p.read x k z.1 z.2 u.1) u.2),z.1,u.1,coins.2.2)

theorem wire_sum (x : X) (k : Seed) (F : SplitTape r × SplitTape l → Dice r l → Nat) :
    mass (randoms r l) (fun c => F (decodeInput p x k c).1 (decodeInput p x k c).2) =
    mass (shares r l) (fun y => mass (dice r l) (F y)) := by
  let f := fun (a : RawTape r) (b : SplitTape r) (c : RawTape l) (e : SplitTape l) =>
    mass (draws 1024 16 r) fun u => F (b,e) (a,c,u)
  let g := fun (a : RawTape r) (b : SplitTape r) => mass (inputs l) fun ys =>
    let u := Post.separate (g := 8704) (t := 8832) ys
    f a b u.1 (expose (p.read x k a b u.1) u.2)
  simp only [randoms,shares,dice,mass_pairs]
  refine Eq.trans (Post.fresh_layout g) ?_
  apply mass_congr; intro b
  rw [mass_swap (independentDraws l)]
  apply mass_congr; intro a
  exact lost_layout (p.read x k a b) (f a b)

def system : Chain Seed X (Random r l) :=
  ⟨seeds,randoms r l,fun side x k c =>
    let z := decodeInput p x k c
    (p.select x z.1).step cfg side k z.2,finish⟩

theorem decompose (x : X) (a : Bool) (F : Edge Seed X → Nat) :
    (system cfg p finish).sumStep x a F =
    mass (shares r l) (fun y => (device cfg (fun u => p.select u y) l finish).sumStep x a F) := by
  simp only [Chain.sumStep,device,system]
  rw [mass_swap (shares r l)]
  apply mass_congr; intro k
  exact wire_sum p x k (fun y c => F ((p.select x y).step cfg a k c))

include p in
theorem wire_size (x : X) (k : Seed) :
    (randoms r l).length = (shares r l).length * (dice r l).length := by
  have h := wire_sum p x k (fun _ _ => 1)
  simpa only [mass_const,Nat.mul_one] using h

theorem wire_close (strict : cfg.strict = true) :
    (system cfg p finish).Close scale (charge cfg r l) := by
  intro x F a b
  rw [decompose,decompose]
  simp only [device,Chain.sumStep,system]
  apply Nat.le_trans (Post.sum_cost (shares r l) _ _ scale _ fun y =>
    (p.select x y).close cfg strict l F a b)
  apply Nat.le_of_eq
  simp only [wire_size p x ([],[])]
  have aux (a b c d : Nat) : a*(b*(c*d)) = b*(c*(a*d)) := by ac_rfl
  rw [aux (shares r l).length (charge cfg r l) seeds.length (dice r l).length]

theorem wire_fresh (q : Controller X (r+3) l) :
    (system cfg q finish).Fresh := by
  intro x F
  rw [decompose,decompose,← mass_scale_left]
  apply mass_congr; intro y
  have h := ideal_refresh cfg (fun u => q.select u y) l finish x F
  simpa only [device,system] using h

theorem lifetime_wire (strict : cfg.strict = true) (q : Controller X (r+3) l)
    (n : Nat) (a b : Bool) (x : X) :
    let t := system cfg q finish
    scale * t.score n a x ≤ scale * t.score n b x +
    n * charge cfg (r+3) l * (seeds.length * (WC.tapes (randoms (r+3) l) n).length) := by
  have pos : 0 < (system cfg q finish).keys.length := by
    simp only [system]
    exact seeds_pos
  have h := Chain.lifetime (system cfg q finish) scale (charge cfg (r+3) l) pos
    (wire_close cfg q finish strict) (wire_fresh cfg finish q) n a b x
  simpa only [system] using h

theorem ideal_clear (x : X) (k : Seed) {n : Nat} (cs : Tape (Random r l) n) :
    (system cfg p (fun _ => false)).run true k x cs = false := by
  induction cs generalizing x k with
  | nil => rfl
  | cons c cs ih =>
    rw [Chain.run]
    have h (f : View → X) (v : View) :
        follow (fun h y => (system cfg p (fun _ => false)).run true h y cs) (hand f v) =
          false := by
      unfold hand
      split
      · exact ih _ _
      · rfl
    simp only [system,Session.step,ite_true,Session.emit]
    exact h _ _

/-- With the terminal test false, true means a sender/receiver discrepancy,
an accepted unsolicited set, or a correct candidate for a lost slot. -/
theorem lifetime_failure (strict : cfg.strict = true) (q : Controller X (r+3) l)
    (n : Nat) (x : X) :
    scale * (system cfg q (fun _ => false)).score n false x ≤
      n * charge cfg (r+3) l * (seeds.length * (WC.tapes (randoms (r+3) l) n).length) := by
  have h := lifetime_wire cfg (fun _ => false) strict q n false true x
  have zero : (system cfg q (fun _ => false)).score n true x = 0 := by
    simp only [Chain.score,ideal_clear,flag,Bool.false_eq_true,ite_false,mass_const,Nat.mul_zero]
  simpa only [zero,Nat.mul_zero,Nat.zero_add] using h

/-- The byte body of the complementary route uses one XOR for the whole
word and one for the tag. Concatenating them gives exactly the lens shift. -/
theorem other_body {u t : Nat} (x a : BitVec u) (tagVal b : BitVec t) :
    (x ++ tagVal) ^^^ (a ++ b) = ((x ^^^ a) ++ (tagVal ^^^ b)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i < t <;> simp [BitVec.getLsbD_append,e]

/-- The same three positions in the receiver book reproduce the seed,
outside the existing agreement error. No assertion about control packets. -/
theorem same_seed (P : Wide label r) (v : View) (ok : broken P v = false)
    (out : View → X) (k : Seed) (x : X) (go : hand out v = .inr (k,x)) :
    ∃ (a b c : Block) (u w z : Pad 16) (ackA ackB ackC : Bytes),
      v.1[0]? = some (u,some (ackA,a)) ∧ v.1[1]? = some (w,some (ackB,b)) ∧
      v.1[2]? = some (z,some (ackC,c)) ∧ cut a b c = k := by
  have eq : v.2.1 = remotePay v.1 (ballot P v.1) := by
    simp [broken] at ok
    exact ok.2
  unfold hand at go
  split at go
  · rename_i a b c rest h
    rw [eq] at h
    obtain ⟨u,aa,ha⟩ := Post.no_unbacked v.1 (ballot P v.1) 0 a (by rw [h]; rfl)
    obtain ⟨w,bb,hb⟩ := Post.no_unbacked v.1 (ballot P v.1) 1 b (by rw [h]; rfl)
    obtain ⟨z,cc,hc⟩ := Post.no_unbacked v.1 (ballot P v.1) 2 c (by rw [h]; rfl)
    simp only [Sum.inr.injEq,Prod.mk.injEq] at go
    exact ⟨a,b,c,u,w,z,aa,bb,cc,ha,hb,hc,go.1⟩
  · contradiction

end Lifetime
end Retry.Renewal.Onward
