import ReserveCut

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

open Direct (adapt put showView paint credit)

/-- The controller can depend on acceptance and the reply but not on reserved blocks. -/
def blind : Nat → {b : Cache d w} → {n : Nat} → Net d w m label b n → Net d w m label b n
  | 0, _, _, p => p
  | _+1, _, _, .done => .done
  | t+1, _, _, .step j a next => .step j a fun u e => blind t (next u (put 0 e))

theorem same_plan (t : Nat) (p : Net d w m label start r) (f g : Nat → Chunk d w)
    (eq : ∀ i, f (i+t) = g (i+t)) : adapt (blind t p) f = adapt (blind t p) g := by
  induction t generalizing start r f g with
  | zero =>
    have e : f = g := funext eq
    rw [e]
  | succ t ih =>
    cases p with
    | done => rfl
    | step j a next =>
      simp only [blind,adapt]
      congr 1
      funext u e
      have h (x : Chunk d w) : put 0 (put x e) = put 0 e := by cases e <;> rfl
      rw [h,h]
      exact ih _ _ _ eq

abbrev View := PairView 1024 16

/-- Failure to collect all three sender credits terminates this chain. -/
def hand {X : Type} (out : View → X) (v : View) : Edge Seed X :=
  match v.2.1 with
  | some a :: some b :: some c :: rest =>
    .inr (cut a b c,out (v.1.drop 3,rest,v.2.2))
  | _ => .inl false

theorem drop_paint (t : Nat) (f : Nat → Block) (b : Book 1024 16) :
    (paint f b).drop t = paint (fun i => f (i+t)) (b.drop t) := by
  induction t generalizing b f with
  | zero => rfl
  | succ t ih =>
    cases b with
    | nil => rfl
    | cons z b => exact ih (fun i => f (i+1)) b

def three (a b c : Block) (ys : Ledger.Coins 1024 16 r) : Nat → Block :=
  offsets (.cons a (.cons b (.cons c ys)))

theorem hand_three {X : Type} (out : View → X) (v : View) (a b c : Block)
    (ys : Ledger.Coins 1024 16 r) :
    hand out (showView (three a b c ys) v) =
    renew (cut a b c) (hand out (showView (three 0 0 0 ys) v)) := by
  obtain ⟨book,pay,pool⟩ := v
  have h (a b c : Block) :
      (paint (three a b c ys) book).drop 3 = paint (offsets ys) (book.drop 3) :=
    drop_paint _ _ _
  simp only [showView,hand,h]
  match pay with
  | some _ :: some _ :: some _ :: _ => rfl
  | none :: _ | [] | [some _] | some _ :: none :: _
  | [some _,some _] | some _ :: some _ :: none :: _ => rfl

theorem average_three {X : Type} (F : Edge Seed X → Nat) (z : Edge Seed X) :
    seeds.length * sample3 (fun s => F (renew s z)) =
    sample3 (fun s => mass seeds fun h => F (renew h (renew s z))) := by
  rw [uniform_cut]
  have e (h s : Seed) : renew h (renew s z) = renew h z := by cases z <;> rfl
  simp only [sample3,e,mass_const]
  exact (show ∀ n v : Nat, n^3*v = n*(n*(n*v)) from
    fun n v => by simp [Nat.pow_succ,Nat.mul_assoc]) _ _

theorem reseed {X : Type} (p : Wide label (r+3)) (out : View → X)
    (V : Wide label (r+3) → View) (F : Edge Seed X → Nat) :
    let z := fun ys : Ledger.Coins 1024 16 (r+3) =>
      hand out (showView (offsets ys) (V (adapt (blind 3 p) (offsets ys))))
    seeds.length * mass (draws 1024 16 (r+3)) (fun ys => F (z ys)) =
    mass (draws 1024 16 (r+3)) (fun ys => mass seeds fun k => F (renew k (z ys))) := by
  intro z
  have expand (G : Ledger.Coins 1024 16 (r+3) → Nat) :
      mass (draws 1024 16 (r+3)) G = mass (draws 1024 16 r) fun ys =>
        mass blocks fun a => mass blocks fun b => mass blocks fun c =>
          G (.cons a (.cons b (.cons c ys))) := by
    unfold draws
    rw [mass_tapes,mass_swap]
    rw [mass_tapes,mass_swap]
    rw [mass_tapes,mass_swap]
    apply mass_congr; intro ys
    have swap (c : Block) := mass_swap blocks blocks (fun b a => G (.cons a (.cons b (.cons c ys))))
    change mass blocks (fun c => mass blocks (fun b => mass blocks (fun a => _))) = _
    rw [mass_congr _ swap,mass_swap]
    apply mass_congr; intro a
    rw [mass_swap]
  rw [expand,expand,← mass_scale_left]
  apply mass_congr; intro ys
  let u := z (.cons 0 (.cons 0 (.cons 0 ys)))
  have eq (a b c : Block) : z (.cons a (.cons b (.cons c ys))) = renew (cut a b c) u := by
    change hand out (showView (three a b c ys) (V (adapt (blind 3 p) (three a b c ys)))) = _
    rw [same_plan 3 p (three a b c ys) (three 0 0 0 ys) (fun _ => rfl),hand_three]
    rfl
  simp only [eq]
  exact average_three F u

end Lifetime
end Retry.Renewal.Onward
