import MaterialCut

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

open Direct (showView adapt put credit paint)

/-- A control-only epoch: decisions see replies and public tags but no block
values. The selected carrier can be chosen from this redacted history. -/
def closed (p : Net d w m label start r) := adapt p (fun _ => 0)

theorem closed_fixed (p : Net d w m label start r) (f : Nat → Chunk d w) :
    adapt (closed p) f = closed p := by
  unfold closed
  induction p generalizing f with
  | done => rfl
  | step j a next ih =>
    simp only [adapt]
    congr 1
    funext u e
    have eq : put 0 (put (f 0) e) = put 0 e := by cases e <;> rfl
    rw [eq]
    exact ih _ _ _

def publicView := showView (d := 1024) (w := 16) (fun _ => 0)

theorem redacted (v : View) (f : Nat → Block) :
    publicView (showView f v) = publicView v := by
  have eq (b : Book 1024 16) (g : Nat → Block) :
      paint (fun _ => 0) (paint g b) = paint (fun _ => 0) b := by
    induction b generalizing g with
    | nil => rfl
    | cons z b ih =>
      obtain ⟨u,e⟩ := z
      have h : put 0 (put (g 0) e) = put 0 e := by cases e <;> rfl
      simp only [paint,ih,h]
  have ec (b : Pay 1024 16) (g : Nat → Block) :
      credit (fun _ => 0) (credit g b) = credit (fun _ => 0) b := by
    induction b generalizing g with
    | nil => rfl
    | cons e b ih => cases e <;> simp only [credit,ih,Option.map_none,Option.map_some]
  simp only [publicView,showView,eq,ec]

def marked (carrier : Nat) (z : Slot 16 × Option Block) : Bool :=
  z.1.sent && z.2.isSome && (decide (z.1.id ∈ [8,9,10]) || decide (z.1.id = carrier))

def pick : Nat → List Bool → Pay 1024 16 → List Block
  | n+1, b::bs, y::ys =>
    if b then y.getD 0 :: pick n bs ys else pick n bs ys
  | _, _, _ => []

def samples : Nat → (List Block → Nat) → Nat
  | 0, F => F []
  | n+1, F => mass blocks fun x => samples n fun xs => F (x::xs)

/-- The same multiplicity works for every test, including one chosen
from the redacted history. Missing or unmarked positions are discarded. -/
theorem pick_law (n : Nat) (bs : List Bool) (pay : Pay 1024 16)
    (valid : ∀ i : Nat, bs[i]? = some true → ∃ x, pay[i]? = some (some x)) :
    ∃ t c, ∀ F : List Block → Nat,
      mass (draws 1024 16 n) (fun ys => F (pick n bs (credit (offsets ys) pay))) =
      c * samples t F := by
  induction n generalizing bs pay with
  | zero =>
    refine ⟨0,1,fun F => ?_⟩
    simp only [draws,mass_tapes_zero,pick,samples,Nat.one_mul]
  | succ n ih =>
    cases bs with
    | nil =>
      refine ⟨0,(draws 1024 16 (n+1)).length,fun F => ?_⟩
      simp only [pick,mass_const,samples]
    | cons b bs =>
      cases pay with
      | nil =>
        refine ⟨0,(draws 1024 16 (n+1)).length,fun F => ?_⟩
        simp only [credit,pick,mass_const,samples]
      | cons y pay =>
        obtain ⟨t,c,law⟩ := ih bs pay (fun i => valid (i+1))
        unfold draws at law
        cases b with
        | false =>
          refine ⟨t,blocks.length*c,fun F => ?_⟩
          simp only [draws,mass_tapes,credit,pick,Bool.false_eq_true,ite_false,offsets,
            law,mass_const,Nat.mul_assoc]
        | true =>
          obtain ⟨x,h⟩ := valid 0 rfl
          have e : y = some x := Option.some.inj h
          subst y
          refine ⟨t+1,c,fun F => ?_⟩
          rw [draws,mass_tapes,samples,← mass_scale_left]
          apply mass_congr; intro a
          exact law (fun ys => F (a::ys))

def takeMarks (c : Nat) (slots : List (Slot 16)) (pay : Pay 1024 16) :=
  (slots.zip pay).map (marked c)

theorem marks_ok (c : Nat) (slots : List (Slot 16)) (pay : Pay 1024 16)
    (i : Nat) (yes : (takeMarks c slots (credit (fun _ => 0) pay))[i]? = some true) :
    ∃ x, pay[i]? = some (some x) := by
  induction i generalizing slots pay with
  | zero =>
    cases slots <;> cases pay <;> simp [takeMarks,credit,marked] at yes
    rename_i y ys
    cases y <;> simp_all
  | succ i ih =>
    cases slots <;> cases pay <;> simp only [takeMarks,credit,List.zip_nil_left,List.zip_nil_right,List.map_nil,
      List.getElem?_nil,List.zip_cons_cons,List.map_cons,List.getElem?_cons_succ] at yes
    all_goals first | contradiction | exact ih _ _ yes

structure Contract (X : Type) where
  carrier : Nat
  policy : Policy X
  digest : Digest

def ready (c : Nat) (slots : List (Slot 16)) (pay : Pay 1024 16) :=
  decide (10 < c) &&
    decide (((slots.zip pay).filter (marked c)).map (fun z => z.1.id) = [8,9,10,c])

def finish (d : Contract X) (ok ref : Bool) (k : Bytes) : List Block → Result X
  | [a,b,c,z] => if ok then send d.policy d.digest ref k a b c z else .inl false
  | _ => .inl false

def named (P : Wide label r) (choose : View → Contract X) (ref : Bool) (k : Bytes)
    (v : View) : Result X :=
  let u := publicView v
  let d := choose u
  let slots := logOf (closed P) u.1
  let ok := ready d.carrier slots u.2.1
  finish d ok ref k (pick r (takeMarks d.carrier slots u.2.1) v.2.1)

theorem samples_congr (n : Nat) (F G : List Block → Nat)
    (e : ∀ xs, xs.length = n → F xs ≤ G xs) : samples n F ≤ samples n G := by
  induction n generalizing F G with
  | zero => exact e [] rfl
  | succ n ih =>
    simp only [samples]
    apply mass_mono; intro a
    apply ih; intro xs eq
    exact e _ (by simp [eq])

theorem transfer (P : Wide label r) (choose : View → Contract X) (v : View) (a b : Bool)
    (F G : Result X → Nat) (stop : F (.inl false) ≤ G (.inl false))
    (four : ∀ (p : Policy X) (h : Digest),
      mass dataKeys (fun k => allFour (fun i j l d => F (send p h a k i j l d))) ≤
      mass dataKeys (fun k => allFour (fun i j l d => G (send p h b k i j l d)))) :
    mass dataKeys (fun k => mass (draws 1024 16 r) fun ys =>
      F (named P choose a k (showView (offsets ys) v))) ≤
    mass dataKeys (fun k => mass (draws 1024 16 r) fun ys =>
      G (named P choose b k (showView (offsets ys) v))) := by
  let u := publicView v
  let d := choose u
  let slots := logOf (closed P) u.1
  let ok := ready d.carrier slots u.2.1
  let bs := takeMarks d.carrier slots u.2.1
  obtain ⟨n,c,law⟩ := pick_law r bs v.2.1 (marks_ok _ _ _)
  have form (k : Bytes) (H : Result X → Nat) (side : Bool) :
      mass (draws 1024 16 r) (fun ys => H (named P choose side k (showView (offsets ys) v))) =
      c * samples n (fun xs => H (finish d ok side k xs)) := by
    simp only [named,redacted]
    exact law (fun xs => H (finish d ok side k xs))
  simp only [form,mass_scale_left]
  apply Nat.mul_le_mul_left
  by_cases e : n = 4 ∧ ok = true
  · rw [e.1,e.2]
    exact four d.policy d.digest
  apply mass_mono; intro k
  apply samples_congr; intro xs hx
  have no (side : Bool) : finish d ok side k xs = .inl false := by
    unfold finish
    split
    · have ne : ok ≠ true := fun h => e ⟨by simpa using hx.symm,h⟩
      simp [ne]
    · rfl
  rw [no,no]; exact stop

end Transition

end Lifetime
end Retry.Renewal.Onward
