import StreamMix

set_option autoImplicit false
namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime.Transition.Stream
open Direct (adapt showView paint credit put)
variable {X : Type}

local notation "docScale" => (2^128 * R 1024 16 * List.length (words 512))
local notation "docFee" => (R 1024 16 * List.length (words 512) + 8*(2^128*R 1024 16))

variable {l : Nat} (cfg : Config) (p : Controller X r l) (make : X → Choice X)

/-- A stopped run also applies the test to the visible application trace
before attempting a transition. The chain carries a real derived secret. -/
def machine (test : X → Bool) : Chain Full X (Random r l) :=
  ⟨fullKeys,randoms r l,fun side x k c =>
    let u := decodeInput p x k.2 c
    hybrid cfg (p.select x u.1) make test side side k u.2,test⟩

variable (test : X → Bool)

theorem decompose (x : X) (a : Bool) (F : Result X → Nat) :
    (machine cfg p make test).sumStep x a F =
    mass (shares r l) (fun y => evalStep cfg (p.select x y) make test l a a F) := by
  simp only [Chain.sumStep,machine,evalStep]
  rw [mass_swap (shares r l)]
  apply mass_congr; intro k
  exact wire_sum p x k.2 (fun y c => F (hybrid cfg (p.select x y) make test a a k c))

theorem refresh :
    (machine cfg p make test).Fresh := by
  intro x F
  rw [decompose,decompose,← mass_scale_left]
  apply mass_congr; intro y
  simp only [machine]
  exact regenerate cfg (p.select x y) make test l F

theorem total (strict : cfg.strict = true) :
    (machine cfg p make test).Close (scale * docScale)
      (docScale * charge cfg r l + scale * docFee) := by
  intro x F a b
  rw [decompose,decompose]
  let A := docScale * charge cfg r l + scale * docFee
  have h := Post.sum_cost (shares r l)
    (fun y => evalStep cfg (p.select x y) make test l a a (fun v => flag (F v)))
    (fun y => evalStep cfg (p.select x y) make test l b b (fun v => flag (F v)))
    (scale * docScale) (A * (fullKeys.length * (dice r l).length))
    (fun y => combined cfg (p.select x y) make test strict l F a b)
  have eq (u v w z : Nat) : u*(v*(w*z)) = v*(w*(u*z)) := by ac_rfl
  rw [eq (shares r l).length A fullKeys.length (dice r l).length,
    ← wire_size p x ([],[])] at h
  simp only [machine]
  exact h

theorem full_pos : 0 < fullKeys.length := by
  have keypos (n : Nat) : 0 < (byteKeys n).length := by
    rw [byte_length]; exact Nat.pow_pos (by decide)
  rw [fullKeys,pairs_length,dataKeys]
  exact Nat.mul_pos (keypos 1040) seeds_pos

/-- Any finite horizon. Immediate application feedback from ID 12 onward,
with a single carrier for either an unsolicited check or an offered ticket. -/
theorem lifetime_stream (strict : cfg.strict = true) (n : Nat) (a b : Bool) (x : X) :
    let t := machine cfg p make test
    scale * docScale * t.score n a x ≤ scale * docScale * t.score n b x +
      n * (docScale * charge cfg r l + scale * docFee) *
        (t.keys.length * (WC.tapes t.coins n).length) := by
  have pos : 0 < (machine cfg p make test).keys.length := by
    simp only [machine]; exact full_pos
  exact Chain.lifetime (machine cfg p make test) (scale * docScale)
    (docScale * charge cfg r l + scale * docFee) pos (total cfg p make test strict)
    (refresh cfg p make test) n a b x

theorem no_alarm (x : X) (k : Full) {n : Nat} (cs : Tape (Random r l) n) :
    (machine cfg p make (fun _ => false)).run true k x cs = false := by
  induction cs generalizing k x with
  | nil => rfl
  | cons c cs ih =>
    rw [Chain.run]
    let next := fun s y => (machine cfg p make (fun _ => false)).run true s y cs
    have safe (mode : Mode X) (old : Bytes) (xs : List Block) :
        follow next (report false (enact mode true old xs)) = false := by
      unfold enact
      split
      · simp only [send,check,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,ideal]
        split
        · exact ih _ _
        · rfl
      · rfl
      · rfl
    simp only [machine,hybrid,Rounds.step,ite_true,Rounds.emit,deliver,process]
    exact safe _ _ _

theorem stream_alarm (strict : cfg.strict = true) (n : Nat) (x : X) :
    let t := machine cfg p make (fun _ => false)
    scale * docScale * t.score n false x ≤
      n * (docScale * charge cfg r l + scale * docFee) *
        (t.keys.length * (WC.tapes t.coins n).length) := by
  have q := lifetime_stream cfg p make (fun _ => false) strict n false true x
  have zero : (machine cfg p make (fun _ => false)).score n true x = 0 := by
    simp only [Chain.score,no_alarm,flag,Bool.false_eq_true,ite_false,mass_const,Nat.mul_zero]
  have aux (d m u v : Nat) (h : d*u ≤ d*v + m) (z : v = 0) : d*u ≤ m := by
    simpa [z] using h
  exact aux (scale * docScale) _ _ _ q zero


end Lifetime.Transition.Stream
end Retry.Renewal.Onward
