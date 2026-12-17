import Escrow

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

abbrev RawTape (n : Nat) := Tape (Raw 1024 16) n
def raw (n : Nat) := WC.tapes (words (Wd 1024 16)) n
abbrev Dice (n l : Nat) := RawTape n × RawTape l × Ledger.Coins 1024 16 n
def dice (n l : Nat) := pairs (raw n) (pairs (raw l) (draws 1024 16 n))
def scale := N 16 * R 1024 16
def charge (cfg : Config) (n l : Nat) :=
  let q := Post.budget (wire cfg) 0 n
  (2*q*R 1024 16 + q*N 16) + l*R 1024 16

/-- The controller can use the entire prior visible history. Split shares and other
independent public coins can be fixed in advance. Hidden lost words are not inputs.
Only the first three slots may supply the next seed. -/
structure Session (X : Type) (n : Nat) where
  lab : Bytes
  size : lab.length = 8
  plan : Wide lab n
  guess : View → Bytes → Nat → Option (Pad 16)
  out : View → Bytes → X

variable {X : Type} {l : Nat} (cfg : Config) (s : Session X r)
namespace Session

def view (k : Seed) (xs : RawTape r) (p : Wide s.lab r) :=
  reference (Post.wideHash k.1) cfg p ⟨k.2,0⟩ xs

def actual (k : Seed) (xs : RawTape r) :=
  real (Post.wideHash k.1) cfg (blind 3 s.plan) ⟨k.2,0⟩ xs

def emit (k : Bytes) (v : View) := hand (fun w => s.out w k) v

/-- A true halt records a discrepancy. A false halt records insufficient credits. -/
def plain (side : Bool) (k : Seed) (xs : RawTape r) (lost : RawTape l) : Edge Seed X :=
  if side then s.emit k.1 (s.view cfg k xs (blind 3 s.plan))
  else
    let v := s.actual cfg k xs
    if broken (blind 3 s.plan) v || hit lost (s.guess v k.1) then .inl true else s.emit k.1 v

def step (side : Bool) (k : Seed) (c : Dice r l) : Edge Seed X :=
  if side then
    let f := offsets c.2.2
    s.emit k.1 (Direct.showView f (s.view cfg k c.1 (Direct.adapt (blind 3 s.plan) f)))
  else s.plain cfg false k c.1 c.2.1

def gap (k : Seed) (xs : RawTape r) :=
  fault (Post.wideHash k.1) cfg (compile (blind 3 s.plan) []) ⟨k.2,0⟩ [] xs
    (ballot (blind 3 s.plan))

theorem point (strict : cfg.strict = true) (k : Seed) (fr : Frontier (names k.2))
    (xs : RawTape r) (lost : RawTape l) (F : Edge Seed X → Bool) (a b : Bool) :
    flag (F (s.plain cfg a k xs lost)) ≤ flag (F (s.plain cfg b k xs lost)) +
    flag (s.gap cfg k xs) + flag (hit lost (s.guess (s.actual cfg k xs) k.1)) := by
  cases e : s.gap cfg k xs with
  | true => generalize F _ = z; cases z <;> simp [flag] <;> omega
  | false =>
    cases u : hit lost (s.guess (s.actual cfg k xs) k.1) with
    | true => generalize F _ = z; cases z <;> simp [flag] <;> omega
    | false =>
      have eq : s.actual cfg k xs = s.view cfg k xs (blind 3 s.plan) :=
        coupled _ cfg strict s.size _ _ _ fr e
      have ok : broken (blind 3 s.plan) (s.actual cfg k xs) = false :=
        sound _ cfg strict s.size _ _ _ fr e
      simp only [plain,u,ok,Bool.or_self,Bool.false_eq_true,ite_false,flag,Nat.add_zero]
      simp only [eq,ite_self]
      exact Nat.le_refl _

theorem integrate (F : Edge Seed X → Bool) (side : Bool) (l : Nat) :
    mass seeds (fun k => mass (dice r l) fun c => flag (F (s.step cfg side k c))) =
    mass seeds (fun k => mass (dice r l) fun c =>
      flag (F (s.plain cfg side k c.1 c.2.1))) := by
  cases side with
  | false => rfl
  | true =>
    have h := Direct.exact_reference cfg (byteKeys 1104) Post.wideHash (blind 3 s.plan) 0
      (fun v k => F (s.emit k v)) true false
    unfold Direct.experiment at h
    simp only [zero_tape,ite_true,Bool.false_eq_true,ite_false] at h
    rw [Direct.swap_coins, Direct.swap_coins] at h
    simp only [joint2_nil,joint] at h
    simp only [seeds,dice,mass_pairs,step,plain,view,ite_true,mass_const,mass_scale_left]
    simp only [mass_const,mass_scale_left] at h
    rw [pairs_length,Nat.mul_assoc]
    exact congrArg ((raw l).length * ·) h


def trials (n : Nat) := pairs seeds (raw n)

theorem length_trials (ks : List Bytes) (ns : List Nat) (d w n : Nat) :
    (pairs (pairs ks (stocks w ns)) (WC.tapes (words (Wd d w)) n)).length =
      total2 (d := d) (w := w) ks ns [] n := by
  simp only [pairs_length,WC.tapes_length,WC.words_length,total2,Retry.Renewal.size,R,
    show (stocks w []).length = 1 from rfl,Nat.mul_one]

theorem gap_bound (strict : cfg.strict = true) :
    scale * mass (trials r) (fun t => flag (s.gap cfg t.1 t.2)) ≤
    (2 * Post.budget (wire cfg) 0 r * R 1024 16 + Post.budget (wire cfg) 0 r * N 16) *
      (trials r).length := by
  have h := wide_onward cfg strict (compile (blind 3 s.plan) []) 0 (ballot (blind 3 s.plan))
  unfold tally at h
  rw [joint2_nil] at h
  have sz : (trials r).length =
      total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r :=
    length_trials _ _ _ _ _
  rw [sz,trials,mass_pairs,seeds,mass_pairs]
  exact h

theorem add_loss {U V : Type} (ts : List U) (ls : List V) (A B N R : Nat)
    (f g : U → V → Nat) (e : U → Nat) (h : U → V → Nat)
    (pt : ∀ t ∈ ts, ∀ v, f t v ≤ g t v + e t + h t v)
    (base : N*R * mass ts e ≤ A * ts.length)
    (extra : ∀ t, N * mass ls (h t) ≤ B * ls.length) :
    N*R * mass ts (fun t => mass ls (f t)) ≤
    N*R * mass ts (fun t => mass ls (g t)) + (A+B*R)*(ts.length*ls.length) := by
  have z := Ticket.mass_mono_mem ts (fun t ht => mass_mono ls (pt t ht))
  simp only [mass_add,mass_const,mass_scale_left] at z
  apply Nat.le_trans (Nat.mul_le_mul_left (N*R) z)
  rw [Nat.mul_add,Nat.mul_add,Nat.add_assoc,Nat.add_mul]
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · rw [Nat.mul_left_comm, Nat.mul_comm ts.length,Nat.mul_left_comm A]
    exact Nat.mul_le_mul_left _ base
  · have e' := mass_mono ts extra
    rw [mass_scale_left,mass_const] at e'
    rw [Nat.mul_comm N R,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left R e')
    exact Nat.le_of_eq (by ac_rfl)

theorem close (strict : cfg.strict = true) (l : Nat) (F : Edge Seed X → Bool) (a b : Bool) :
    scale * mass seeds (fun k => mass (dice r l) fun c => flag (F (s.step cfg a k c))) ≤
    scale * mass seeds (fun k => mass (dice r l) fun c => flag (F (s.step cfg b k c))) +
      charge cfg r l * (seeds.length * (dice r l).length) := by
  let fn := fun (side : Bool) (t : Seed × RawTape r) (v : RawTape l) =>
    flag (F (s.plain cfg side t.1 t.2 v))
  have zz := add_loss (trials r) (raw l) _ l (N 16) (R 1024 16) (fn a) (fn b)
    (fun t => flag (s.gap cfg t.1 t.2))
    (fun t v => flag (hit v (s.guess (s.actual cfg t.1 t.2) t.1.1)))
    (by
      rintro ⟨⟨k,p⟩,xs⟩ ht v
      simp [trials,seeds,pairs] at ht
      apply s.point cfg strict _ _ _ v F a b
      change Frontier (names p)
      rw [show names p = Octet.up from stock_names _ _ ht.1.2]
      exact Returns.roots)
    (s.gap_bound cfg strict) (fun _ => lost_bound _ _ _ _)
  have eq (u : Bool) : mass seeds (fun k => mass (dice r l) fun c =>
      flag (F (s.step cfg u k c))) =
      (draws 1024 16 r).length * mass (trials r) (fun t => mass (raw l) (fn u t)) := by
    rw [s.integrate]
    simp only [trials,dice,mass_pairs,fn,mass_const,mass_scale_left]
  rw [eq,eq,Nat.mul_left_comm scale,Nat.mul_left_comm scale]
  apply Nat.le_trans (Nat.mul_le_mul_left _ zz)
  rw [Nat.mul_add]
  apply Nat.le_of_eq
  have sz : (draws 1024 16 r).length * ((trials r).length * (raw l).length) =
      seeds.length * (dice r l).length := by
    simp only [trials,dice,pairs_length]
    exact (show ∀ a b c d : Nat, a * (b*c*d) = b*(c*(d*a)) from
      fun _ _ _ _ => by ac_rfl) _ _ _ _
  rw [← sz, Nat.mul_left_comm (charge cfg r l) (draws 1024 16 r).length]
  simp only [scale,charge]

end Session

def device (plan : X → Session X r) (l : Nat) (finish : X → Bool) : Chain Seed X (Dice r l) :=
  ⟨seeds,dice r l,fun side x => (plan x).step cfg side,finish⟩

theorem ideal_refresh (plan : X → Session X (r+3)) (l : Nat) (finish : X → Bool) :
    (device cfg plan l finish).Fresh := by
  intro x F
  simp only [Chain.sumStep,device,dice,mass_pairs,Session.step,ite_true]
  rw [← mass_scale_left]
  apply mass_congr; intro k
  rw [← mass_scale_left]
  apply mass_congr; intro xs
  rw [← mass_scale_left]
  apply mass_congr; intro lost
  exact reseed (plan x).plan (fun w => (plan x).out w k.1) ((plan x).view cfg k xs) F

theorem seeds_pos : 0 < seeds.length := by
  have pos (n w : Nat) (ns : List Nat) :
      0 < (pairs (byteKeys n) (stocks w ns)).length := by
    rw [pairs_length,byteKeys,List.length_map,WC.words_length,stock_size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact pos _ _ _

/-- Uniform per-session caps, strict counting. In either direction the gap is
at most n times ((2q+l)/2^128 + q/2^8704). The synchronised private handoff
excludes the transport of tickets, receipts, persistence and rollback. -/
theorem profile6 (strict : cfg.strict = true) (plan : X → Session X (r+3))
    (l n : Nat) (finish : X → Bool) (a b : Bool) (x : X) :
    let p := device cfg plan l finish
    scale * p.score n a x ≤ scale * p.score n b x +
      n * charge cfg (r+3) l * (seeds.length * (WC.tapes (dice (r+3) l) n).length) := by
  have positive : 0 < (device cfg plan l finish).keys.length := by
    simp only [device]
    exact seeds_pos
  have step : (device cfg plan l finish).Close scale (charge cfg (r+3) l) := by
    intro y F u v
    simp only [Chain.sumStep,device]
    exact (plan y).close cfg strict l F u v
  have h := Chain.lifetime (device cfg plan l finish) scale (charge cfg (r+3) l) positive step
    (ideal_refresh cfg plan l finish) n a b x
  simpa only [device] using h

end Lifetime
end Retry.Renewal.Onward
