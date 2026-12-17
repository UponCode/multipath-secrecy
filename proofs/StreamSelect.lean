import StreamDraw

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

/-- Only present receiver entries below 12 can contribute to a ticket.
The flags themselves are computed from the visible record. -/
def collect : {b : Cache d w} → {n : Nat} → Net d w m label b n →
    Book d w → List Bool → List (Chunk d w)
  | _, _, .step j a next, (u,e)::ys, b::bs =>
    let tail := if a.own then collect (next u (exposeEntry j e)) ys bs
                else collect (next 0 (exposeEntry j e)) ys bs
    if b && decide (j < 12) && e.isSome then (e.map Prod.snd).getD 0 :: tail else tail
  | _, _, _, _, _ => []

variable {buf : Cache 1024 16}

theorem selected (P : Net 1024 16 m label buf r) (ys : Book 1024 16) (bs : List Bool) :
    ∃ n c, ∀ F : List Block → Nat,
      mass (draws 1024 16 r) (fun z => F (collect P (rekey P (offsets z) ys) bs)) =
      c * samples n F := by
  induction P generalizing ys bs with
  | done =>
    refine ⟨0,1,fun F => ?_⟩
    simp only [draws,mass_tapes_zero,collect,samples,Nat.one_mul]
  | @step buf r j a next ih =>
    cases ys with
    | nil =>
      refine ⟨0,(draws 1024 16 (r+1)).length,fun F => ?_⟩
      simp only [rekey,collect,mass_const,samples]
    | cons row ys =>
      obtain ⟨u,e⟩ := row
      cases bs with
      | nil =>
        refine ⟨0,(draws 1024 16 (r+1)).length,fun F => ?_⟩
        simp only [rekey,collect,mass_const,samples]
      | cons b bs =>
        let v := if a.own then u else 0
        let Q := next v (exposeEntry j e)
        obtain ⟨n,c,law⟩ := ih v (exposeEntry j e) ys bs
        have eq (x : Block) (zs : Ledger.Coins 1024 16 r) :
            collect (.step j a next) (rekey (.step j a next)
              (offsets (.cons x zs)) ((u,e)::ys)) (b::bs) =
            let rest := collect Q (rekey Q (offsets zs) ys) bs
            if b && decide (j < 12) && e.isSome then x :: rest else rest := by
          unfold Q
          cases own : a.own
          · rw [show v = 0 by simp [v,own]]
            simp only [rekey,offsets,collect,own,Bool.false_eq_true,ite_false,expose_revise]
            cases e <;> by_cases h : j < 12 <;> simp [revise,h,put]
          · rw [show v = u by simp [v,own]]
            simp only [rekey,offsets,collect,own,ite_true,expose_revise]
            cases e <;> by_cases h : j < 12 <;> simp [revise,h,put]
        unfold draws at law
        cases yes : b && decide (j < 12) && e.isSome with
        | false =>
          refine ⟨n,blocks.length*c,fun F => ?_⟩
          simp only [draws,mass_tapes,eq,yes,Bool.false_eq_true,ite_false,Q,law,mass_const,
            Nat.mul_assoc]
        | true =>
          refine ⟨n+1,c,fun F => ?_⟩
          rw [draws,mass_tapes,samples,← mass_scale_left]
          apply mass_congr; intro x
          simp only [eq,yes,ite_true]
          exact law (fun zs => F (x::zs))

def visible (P : Net 1024 16 m label buf r) (ys : Book 1024 16) (p : Pool 16) : View :=
  build (shield P) (rekey P (fun _ => 0) ys) p

theorem invariant (P : Net 1024 16 m label buf r) (ys : Book 1024 16) (p : Pool 16)
    (f : Nat → Block) : visible P (rekey P f ys) p = visible P ys p := by
  simp only [visible,rekey_twice]

/-- A credited application word is exactly the block in the receiver row at
the same time. This implication makes no claim about delivery of its ACK. -/
theorem matching (P : Wide label r) (v : View) (ok : broken (shield P) v = false)
    (i : Nat) (b : Block) (h : v.2.1[i]? = some (some b)) :
    ∃ u ack, v.1[i]? = some (u,some (ack,b)) := by
  simp [broken] at ok
  rw [ok.2] at h
  exact Post.no_unbacked _ _ _ _ h

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
