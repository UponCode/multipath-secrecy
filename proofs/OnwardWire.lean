import OnwardPrivacy

set_option autoImplicit false

/-!
# Honest sending with the actual two-route sampling, and examples

A schedule of honest sends draws every 2192-byte word once: the first 1088 bytes are the
round word, the remaining 1104 bytes the first route's shares. The schedule may choose later
names from accepted blocks and public data. The bounds of `OnwardNet` and `OnwardPrivacy`
hold for this sampling. Hardware randomness is outside the proof.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk)
open Post (SplitTape separate independentDraws fresh_layout PairView)
open Returns (Cache Frontier names)
variable {r : Nat} {label : Bytes}

abbrev Wide (lab : Bytes) (n : Nat) := Net 1024 16 1 lab [] n

def launch (hl : label.length = 8) :
    {n : Nat} → Live.Schedule n → SplitTape n → Wide label n
  | _, .done, .nil => .done
  | _, .step i lo hi answers next, .cons y ys =>
    .step i (Live.send hl i lo hi y answers) fun u e => by
      simp only [Live.send,Post.outbound,Post.remaining,Post.Two.remaining,Post.pairBatch,drop,
        ite_true]
      exact launch hl (next u e) ys

def sampled (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (F : SplitTape r → PairView 1024 16 → Bytes → Nat) :=
  joint (byteKeys 1104) Octet.up fun k (p : Pool 16) =>
    mass (WC.tapes (words (8*2192)) r) fun xs =>
      let z := separate (g := 8704) (t := 8832) xs
      F z.2 (real (Post.wideHash k) cfg (plan z.2) ⟨p,c⟩ z.1) k

theorem sampled_eq (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (F : SplitTape r → PairView 1024 16 → Bytes → Nat) :
    sampled plan cfg c F =
      mass (independentDraws r) fun ys =>
        joint (byteKeys 1104) Octet.up fun k (p : Pool 16) =>
          mass (WC.tapes (words (Wd 1024 16)) r) fun xs =>
            F ys (real (Post.wideHash k) cfg (plan ys) ⟨p,c⟩ xs) k := by
  unfold sampled joint
  rw [mass_swap (independentDraws r)]
  apply mass_congr; intro k
  rw [mass_swap (independentDraws r)]
  apply mass_congr; intro p
  exact fresh_layout (fun xs ys => F ys (real (Post.wideHash k) cfg (plan ys) ⟨p,c⟩ xs) k)

theorem joint2_nil {K : Type} (ks : List K) (ns : List Nat) (F : K → Pool 16 → Pool 16 → Nat) :
    joint2 ks ns [] F = joint ks ns (fun k p => F k p []) := by
  simp [joint2,joint,stocks,mass]

def sampledErrors (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat) :=
  sampled plan cfg c fun ys v _ => flag (broken (plan ys) v)

def bound6 (cfg : Config) (c r : Nat) :=
  (2 * Post.budget (wire cfg) c r * R 1024 16 + Post.budget (wire cfg) c r * N 16) *
    total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r

theorem fresh_auth (plan : SplitTape r → Wide label r) (hl : label.length = 8)
    (cfg : Config) (strict : cfg.strict = true) (c : Nat) :
    N 16 * R 1024 16 * sampledErrors plan cfg c ≤ (independentDraws r).length * bound6 cfg c r := by
  rw [sampledErrors,sampled_eq,← mass_scale_left,← mass_const (independentDraws r)]
  apply mass_mono; intro ys
  have b := wide_net (plan ys) cfg strict hl c
  unfold errors at b
  rw [joint2_nil] at b
  exact b

def sampleGame (plan : SplitTape r → Wide label r) (cfg : Config) (c : Nat)
    (T : SplitTape r → Post.Test Bytes 1024 16) (change : Bool) :=
  mass (Ledger.draws 1024 16 r) fun xs =>
    let f := if change then Ledger.offsets xs else fun _ => 0
    sampled (fun ys => steerNet (plan ys) f) cfg c (fun ys v k => flag (T ys (Live.exhibit f v) k))

theorem fresh_online (plan : SplitTape r → Wide label r) (hl : label.length = 8)
    (cfg : Config) (strict : cfg.strict = true) (c : Nat)
    (T : SplitTape r → Post.Test Bytes 1024 16) (a b : Bool) :
    let value := sampleGame plan cfg c T
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length * ((independentDraws r).length * (2 * bound6 cfg c r)) := by
  unfold sampleGame
  apply Post.sum_cost; intro xs
  dsimp only
  rw [sampled_eq,sampled_eq]
  apply Post.sum_cost; intro ys
  have q := pair_bound (byteKeys 1104) Post.wideHash cfg (plan ys) c (T ys) strict hl Post.wide_xu
    (if a then Ledger.offsets xs else fun _ => 0) (if b then Ledger.offsets xs else fun _ => 0)
  unfold game at q
  simp only [joint2_nil] at q
  exact q

/-- **Sender contract, continued game.** For a schedule of honest sends with the actual
2192-byte sampling: error at most `e`, online distinguishing at most `2e`. -/
theorem sender_contract (hl : label.length = 8) (P : Live.Schedule r) (cfg : Config)
    (strict : cfg.strict = true) (c : Nat) (T : SplitTape r → Post.Test Bytes 1024 16) (a b : Bool) :
    let plan := launch hl P
    let value := sampleGame plan cfg c T
    N 16 * R 1024 16 * sampledErrors plan cfg c ≤ (independentDraws r).length * bound6 cfg c r ∧
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length * ((independentDraws r).length * (2 * bound6 cfg c r)) :=
  ⟨fresh_auth _ hl cfg strict c,fresh_online _ hl cfg strict c T a b⟩

/-! ## Examples on a degenerate tiny hash -/

open Ledger.Demo

/-- An unsolicited set under root 8, then the sender's own 8 (the receiver has spent it), then 9. -/
def resumeDemo (auth : Pad 1) : Net 1 1 1 testLabel [] 3 :=
  Net.step (b := []) 8 (Post.unsolicited (d := 1) rfl 8 (by decide) (by decide) auth) fun _ _ => by
    change Net 1 1 1 testLabel [] 2
    exact Net.step (b := []) 8 (Post.outbound rfl 8 (by decide) (by decide) (2,5) 0 (Post.echoAt 8))
      fun _ _ => by
        change Net 1 1 1 testLabel [] 1
        exact Net.step (b := []) 9 (Post.outbound rfl 9 (by decide) (by decide) (3,4) 0
          (Post.echoAt 9)) fun _ _ => .done

def demoTape : Tape (Raw 1 1) 3 :=
  .cons 0 (.cons (assemble 23 17 18) (.cons (assemble 44 11 12) .nil))

/-- After a refused probe of 8 and the receiver's `noMask` on the sender's 8, root 9 is accepted
and both children of 9 are held. Nothing is flagged. -/
theorem resumed :
    let v := real tinyHash ⟨none,true⟩ (resumeDemo 1) testStock demoTape
    v.1.length = 3 ∧ v.2.1.map Option.isSome = [false,false,true] ∧
      maskOf v.2.2 8 = none ∧ maskOf v.2.2 18 = some 11 ∧ maskOf v.2.2 19 = some 12 ∧
      broken (resumeDemo 1) v = false := by decide +kernel

/-- Deliberately forced: the degenerate hash accepts the probe, and the event flags it. -/
theorem forged_flagged :
    broken (resumeDemo 0) (real tinyHash ⟨none,true⟩ (resumeDemo 0) testStock demoTape) = true := by
  decide +kernel

/-- The same plan stops at the counter limit before the third check. -/
theorem capped :
    (real tinyHash ⟨some 2,true⟩ (resumeDemo 1) testStock demoTape).1.length = 2 := by
  decide +kernel

end Retry.Renewal.Onward
