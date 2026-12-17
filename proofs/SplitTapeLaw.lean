import KeyPieces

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
# Independent public sharing coins for the two-route profile
One 2192-byte draw has 1088 bytes of round value followed by 1088
bytes of random route value and 16 bytes of random route tag. The
second part may be exposed in advance. All costs use the same tape
length, even when some draws are unused.
-/

theorem agreement (P : Net d w m label start r) (v : PairView d w)
    (ok : broken P v = false) (j : Nat) (z : Chunk d w) (got : v.2.1[j]? = some (some z)) :
    ∃ u ack, v.1[j]? = some (u,some (ack,z)) := by
  have e : v.2.1 = remotePay v.1 (ballot P v.1) := by
    simp [broken] at ok
    exact ok.2
  rw [e] at got
  exact no_unbacked _ _ _ _ got

def separate {g t : Nat} :
    {n : Nat} → Tape (BitVec (g+t)) n → Tape (BitVec g) n × Tape (BitVec t) n
  | _, .nil => (.nil,.nil)
  | _, .cons z zs =>
    let p := separate zs
    (.cons (KeyGrowth.outOf z) p.1,.cons (KeyGrowth.padOf z) p.2)

theorem independent {g t : Nat} (n : Nat)
    (F : Tape (BitVec g) n → Tape (BitVec t) n → Nat) :
    mass (WC.tapes (words (g+t)) n) (fun xs =>
      let p := separate (g := g) (t := t) xs
      F p.1 p.2) =
    mass (WC.tapes (words t) n) (fun ys => mass (WC.tapes (words g) n) (fun xs => F xs ys)) := by
  induction n with
  | zero => simp [mass_tapes_zero,separate]
  | succ n ih =>
    rw [mass_tapes,mass_tapes (words t),KeyGrowth.mass_split,mass_swap]
    apply mass_congr
    intro b
    have e (a : BitVec g) := ih (fun xs ys => F (.cons a xs) (.cons b ys))
    simp only [separate,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey]
    rw [mass_congr _ e,mass_swap]
    apply mass_congr
    intro ys
    rw [mass_tapes]

abbrev SplitTape (n : Nat) := Tape (BitVec 8832) n

def openShare (x : BitVec 8832) : Body 1024 16 :=
  (KeyGrowth.outOf (g := 8704) (w := 128) x,KeyGrowth.padOf (g := 8704) (w := 128) x)

theorem fresh_layout (F : Tape (Raw 1024 16) r → SplitTape r → Nat) :
    mass (WC.tapes (words (8*2192)) r) (fun xs =>
      let p := separate (g := 8704) (t := 8832) xs
      F p.1 p.2) =
    mass (WC.tapes (words 8832) r) (fun ys => mass (WC.tapes (words 8704) r) (fun xs => F xs ys)) :=
  independent (g := 8704) (t := 8832) r F

def independentDraws (n : Nat) := WC.tapes (words 8832) n

theorem sum_cost {X : Type} (xs : List X) (F G : X → Nat) (z f : Nat)
    (bound : ∀ x, z * F x ≤ z * G x + f) :
    z * mass xs F ≤ z * mass xs G + xs.length * f := by
  rw [← mass_scale_left,← mass_scale_left,← mass_const xs f,← mass_add]
  exact mass_mono _ bound

theorem split_auth (P : SplitTape r → Net 1024 16 1 label [] r)
    (conf : Config) (hl : label.length = 8) (c : Nat) :
    N 16 * R 1024 16 * mass (independentDraws r) (fun ys =>
      errors (byteKeys 1104) wideHash conf (P ys) c Octet.up) ≤
        (independentDraws r).length *
          overhead 1024 16 r (byteKeys 1104).length (quota conf c r) := by
  have le := mass_mono (independentDraws r) (fun ys => wide_auth (P ys) conf hl c)
  rw [mass_scale_left,mass_const] at le
  exact le

/-- The plan and the observer may both depend on the full sequence
of independent sharing coins. -/
theorem split_replace (P : SplitTape r → Net 1024 16 1 label [] r)
    (conf : Config) (hl : label.length = 8) (c : Nat)
    (test : SplitTape r → Test Bytes 1024 16) (a b : Bool) :
    let value := fun side => mass (independentDraws r) (fun ys =>
      score (byteKeys 1104) wideHash conf (P ys) c (test ys) false side)
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (independentDraws r).length * ((draws 1024 16 r).length *
        (2 * overhead 1024 16 r (byteKeys 1104).length (quota conf c r))) :=
  sum_cost (independentDraws r)
    (fun ys => score (byteKeys 1104) wideHash conf (P ys) c (test ys) false a)
    (fun ys => score (byteKeys 1104) wideHash conf (P ys) c (test ys) false b)
    _ _ (fun ys => wide_replace (P ys) conf hl c (test ys) a b)

end Retry.Renewal.Post
