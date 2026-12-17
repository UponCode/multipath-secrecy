import LivePrivacy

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
# Two-route sampling and online release
A draw is a uniform 17536-bit word, in network order. Its first 8704 bits
give the round word. The remaining 8832 bits give the first route's
value and tag shares. The second route completes both XORs. A schedule
may choose subsequent names using accepted chunks and public information.
The theorem concerns this distribution, not a physical entropy source.
-/
open Post (SplitTape openShare separate independentDraws fresh_layout outbound echoAt)

abbrev Draw (n : Nat) := Tape (BitVec (8*2192)) n
abbrev RawTape (n : Nat) := Tape (Raw 1024 16) n
abbrev Wide (lab : Bytes) (n : Nat) := Net 1024 16 1 lab [] n

/-- One honest sending with an arbitrary response rule. -/
def send (hl : label.length = 8) (i : Nat) (lo : 8 ≤ i) (hi : i < 2^31)
    (coin : BitVec 8832) (answers : Option Bytes → Ballot 16) :=
  outbound hl i lo hi (openShare coin) 0 answers

theorem send_bytes (hl : label.length = 8) (i : Nat) (lo : 8 ≤ i) (hi : i < 2^31)
    (coin : BitVec 8832) (answers : Option Bytes → Ballot 16)
    (x : Raw 1024 16) (u : Pad 16) :
    let a := openShare coin
    feed (chosen (send hl i lo hi coin answers) u) x =
      [Ledger.Demo.wirePart label i 0 a, Ledger.Demo.wirePart label i 1
        (x ^^^ a.1, u ^^^ a.2)] := by
  change [_, Ledger.Demo.wirePart label i 1
    (x ^^^ (openShare coin).1,u ^^^ (openShare coin).2 ^^^ 0)] = _
  simp

inductive Schedule : Nat → Type where
  | done : Schedule 0
  | step {n : Nat} (i : Nat) (lo : 8 ≤ i) (hi : i < 2^31)
      (answers : Option Bytes → Ballot 16)
      (next : Pad 16 → Entry 1024 16 → Schedule n) : Schedule (n+1)

def launch (hl : label.length = 8) :
    {n : Nat} → Schedule n → SplitTape n → Wide label n
  | _, .done, .nil => .done
  | _, .step i lo hi answers next, .cons y ys =>
    .step i (send hl i lo hi y answers) fun u e => by
      simp only [send,outbound,remaining,Post.Two.remaining,Post.pairBatch,drop,ite_true]
      exact launch hl (next u e) ys

/-- The very same tape supplies the words and all public shares.
A fixed per-slot offset is used before selecting the continuation. -/
def sampled (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (F : SplitTape r → PairView 1024 16 → Bytes → Nat) :=
  joint (byteKeys 1104) Octet.up fun k (p : Pool 16) =>
    mass (WC.tapes (words (8*2192)) r) fun xs =>
      let z := separate (g := 8704) (t := 8832) xs
      F z.2 (real (wideHash k) cfg (plan z.2) ⟨p,c⟩ z.1) k

theorem sampled_eq (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (F : SplitTape r → PairView 1024 16 → Bytes → Nat) :
    sampled plan cfg c F =
      mass (independentDraws r) fun ys =>
        joint (byteKeys 1104) Octet.up fun k (p : Pool 16) =>
          mass (WC.tapes (words (Wd 1024 16)) r) fun xs =>
            F ys (real (wideHash k) cfg (plan ys) ⟨p,c⟩ xs) k := by
  unfold sampled joint
  rw [mass_swap (independentDraws r)]
  apply mass_congr
  intro k
  rw [mass_swap (independentDraws r)]
  apply mass_congr
  intro p
  exact fresh_layout (fun xs ys => F ys (real (wideHash k) cfg (plan ys) ⟨p,c⟩ xs) k)

def sampledErrors (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat) :=
  sampled plan cfg c fun ys v _ => flag (broken (plan ys) v)

theorem fresh_auth (plan : SplitTape r → Wide label r) (hl : label.length = 8)
    (cfg : Config) (c : Nat) :
    N 16 * R 1024 16 * sampledErrors plan cfg c ≤
      (independentDraws r).length *
        overhead 1024 16 r (byteKeys 1104).length (quota cfg c r) := by
  rw [sampledErrors,sampled_eq,← mass_scale_left,← mass_const (independentDraws r)]
  exact mass_mono _ (fun ys => wide_auth (plan ys) cfg hl c)

def sampleGame (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (T : SplitTape r → Post.Test Bytes 1024 16) (change : Bool) :=
  mass (Ledger.draws 1024 16 r) fun xs =>
    let f := if change then Ledger.offsets xs else fun _ => 0
    sampled (fun ys => steerNet (plan ys) f) cfg c
      (fun ys v k => flag (T ys (exhibit f v) k))

theorem fresh_online (plan : SplitTape r → Wide label r) (hl : label.length = 8)
    (cfg : Config) (c : Nat) (T : SplitTape r → Post.Test Bytes 1024 16) (a b : Bool) :
    let value := sampleGame plan cfg c T
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length * ((independentDraws r).length *
        (2 * overhead 1024 16 r (byteKeys 1104).length (quota cfg c r))) := by
  unfold sampleGame
  apply Post.sum_cost
  intro xs
  dsimp only
  rw [sampled_eq,sampled_eq]
  apply Post.sum_cost
  intro ys
  exact pair_bound _ _ _ (plan ys) c (T ys) hl wide_xu
    (if a then Ledger.offsets xs else fun _ => 0)
    (if b then Ledger.offsets xs else fun _ => 0)

theorem sender_contract (hl : label.length = 8) (P : Schedule r)
    (cfg : Config) (c : Nat) (T : SplitTape r → Post.Test Bytes 1024 16) (a b : Bool) :
    let plan := launch hl P
    let e := (independentDraws r).length *
      overhead 1024 16 r (byteKeys 1104).length (quota cfg c r)
    let value := sampleGame plan cfg c T
    N 16 * R 1024 16 * sampledErrors plan cfg c ≤ e ∧
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length * ((independentDraws r).length *
        (2 * overhead 1024 16 r (byteKeys 1104).length (quota cfg c r))) :=
  ⟨fresh_auth _ hl cfg c,fresh_online _ hl cfg c T a b⟩

end Retry.Renewal.Live
