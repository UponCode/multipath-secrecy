import SplitTapeLaw

set_option autoImplicit false

namespace Retry.Renewal.Live
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)
open Ledger (Book Entry record reply Chunk)
variable {d w m r : Nat} {K : Type}

/-!
# Online feedback from the receiver
The next policy can inspect the full accepted chunk and confirmation,
including at intermediate steps. No future word or unused mask is passed.
The one-step calculation reuses Ledger.renewal_identity. Its joint sum
leaves both child masks uniform even after fixing the entire entry.
-/

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU keys hash share)

theorem ideal_tail (ks : List K) (ns : List Nat) (i c : Nat) (pass : Bool)
    (T : Entry d w → K → Pool w → Nat) (C : Nat)
    (ih : ∀ r ns, joint ks ns (T r) ≤ C * size w ns) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        T (record out.1) k out.2.masks))) ≤ R d w * C * size w ns := by
  cases pass with
  | false =>
    simp only [ideal,Bool.false_eq_true,ite_false,record,mass_const,WC.words_length,
      mass_scale_left]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih none ns)
  | true =>
    rw [Ledger.renewal_identity]
    have e := mass_mono (words ((8*d+8*w)+8*w)) (fun o =>
      ih (some (ackOf (d := d) (w := w) i o,Data.chunkOf o)) (2*i::(2*i+1)::ns))
    rw [mass_const,WC.words_length,size_cons,size_cons] at e
    rw [split_size]
    apply Nat.le_trans e
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

/-- Uniform cost to cover the suffix if this transition diverges. -/
def allowance (u : Pad w) (A : Action d w m) (i c Z : Nat)
    (T : Entry d w → K → Pool w → Nat) (h : K → Hash d w) (k : K) (p : Pool w)
    (x : Raw d w) :=
  let out := ideal i c p (intact A u) x
  flag (anomalous (h k) u A x) * Z + T (record out.1) k out.2.masks

include xu in
theorem allowance_sum (ns : List Nat) (u : Pad w) (A : Action d w m) (i c Z C : Nat)
    (T : Entry d w → K → Pool w → Nat)
    (ih : ∀ r ns, joint keys ns (T r) ≤ C * size w ns) :
    joint keys ns (fun k p => mass (words (Wd d w))
      (allowance u A i c Z T hash k p)) ≤
      (price d w share keys.length * Z + R d w * C) * size w ns := by
  unfold joint
  unfold allowance
  simp only [mass_add]
  rw [Nat.add_mul]
  apply Nat.add_le_add _ (ideal_tail keys ns i c (intact A u) T C ih)
  simp only [mass_const,mass_scale,mass_scale_left]
  rw [Nat.mul_comm _ (size w ns)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (round_charge xu u A))

inductive Policy (d w m : Nat) : Nat → Type where
  | done (guess : Option (Nat × Pad w)) : Policy d w m 0
  | step {r : Nat} (i : Nat) (act : Pad w → Action d w m)
      (next : Pad w → Entry d w → Policy d w m r) : Policy d w m (r+1)
def fails (H : Hash d w) (cfg : Rules) (probe : Bool) :
    {r : Nat} → Policy d w m r → State w → Tape (Raw d w) r → Bool
  | _, .done g, s, .nil => hit probe s.masks g
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let got := execute H cfg s i (A.body x)
      let want := ideal i s.checks (spend s.masks i) (intact A u) x
      if snapshot got = snapshot want then
        fails H cfg probe (next u (record got.1)) got.2 xs
      else true
    else false

def losses (H : Hash d w) (cfg : Rules) (probe : Bool)
    (P : Policy d w m r) (c : Nat) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs => flag (fails H cfg probe P ⟨p,c⟩ xs)

def bad (ks : List K) (h : K → Hash d w) (cfg : Rules) (probe : Bool)
    (P : Policy d w m r) (c : Nat) (ns : List Nat) :=
  joint ks ns (fun k p => losses (h k) cfg probe P c p)

variable (h : K → Hash d w) (cfg : Rules) (probe : Bool)
  (i : Nat) (act : Pad w → Action d w m)
  (next : Pad w → Entry d w → Policy d w m r) (c : Nat)

def tailCost (u : Pad w) (reply : Entry d w) (k : K) (p : Pool w) :=
  losses (h k) cfg probe (next u reply) (count c) p

def fee (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  allowance u (act u) i c (R d w ^ r) (tailCost h cfg probe next c u) h k p x

theorem step_bound (k : K) (p : Pool w)
    (go : valid cfg c (p.map Prod.fst) i = true) (x : Raw d w) :
    mass (WC.tapes (words (Wd d w)) r) (fun xs =>
      flag (fails (h k) cfg probe (.step i act next) ⟨p,c⟩ (.cons x xs))) ≤
    fee h cfg probe i act next c (tag (h k) ((maskOf p i).getD 0) x) k (spend p i) x := by
  let a := (maskOf p i).getD 0
  let u := tag (h k) a x
  have cond := of_decide_eq_true go
  have mem := List.count_pos_iff.mp (show (p.map Prod.fst).count i > 0 by
    have once := cond.2.2.1; omega)
  have hp : maskOf p i = some a := by
    unfold a
    clear go cond
    induction p with
    | nil => simp at mem
    | cons z p ih =>
      obtain ⟨j,b⟩ := z
      by_cases eq : j = i
      · simp [maskOf,eq]
      · rw [maskOf,ite_eq_right eq]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
  have ha : maskOf p i = some (untag (h k) u x) := by
    unfold untag u tag
    rw [xor_cancel_left]; exact hp
  change _ ≤ fee h cfg probe i act next c u k (spend p i) x
  cases e : anomalous (h k) u (act u) x with
  | true =>
    have ub : ∀ xs : Tape (Raw d w) r,
        flag (fails (h k) cfg probe (.step i act next) ⟨p,c⟩ (.cons x xs)) ≤ 1 := by
      intro xs; unfold flag; split <;> omega
    have le := mass_mono (WC.tapes (words (Wd d w)) r) ub
    rw [mass_const,WC.tapes_length,WC.words_length,Nat.mul_one] at le
    apply Nat.le_trans le
    unfold fee allowance
    rw [e]
    simp only [flag,ite_true,Nat.one_mul]
    exact Nat.le_add_right _ _
  | false =>
    have eq := actual_step (h k) u (act u) x ⟨p,c⟩ cfg i cond.2.1 cond.2.2.2 ha e
    simp only [fails,go,ite_true]
    unfold fee allowance
    rw [e]
    simp only [flag,Bool.false_eq_true,ite_false,Nat.zero_mul,Nat.zero_add]
    change mass _ (fun xs => flag (if snapshot (execute (h k) cfg ⟨p,c⟩ i ((act u).body x)) =
      snapshot (ideal i c (spend p i) (intact (act u) u) x) then
        fails (h k) cfg probe (next u (record (execute (h k) cfg ⟨p,c⟩ i
          ((act u).body x)).1)) (execute (h k) cfg ⟨p,c⟩ i ((act u).body x)).2 xs
        else true)) ≤ _
    rw [eq]
    simp only [ite_true]
    cases e' : intact (act u) u <;> exact Nat.le_refl _

theorem isolate (k : K) (ns : List Nat) (go : valid cfg c ns i = true) :
    mass (stocks w ns) (fun p => losses (h k) cfg probe (.step i act next) c p) ≤
    mass (words (8*w)) (fun u => mass (stocks w (ns.erase i)) (fun p =>
      mass (words (Wd d w)) (fee h cfg probe i act next c u k p))) := by
  let G := fun (a : Pad w) (p : Pool w) => mass (words (Wd d w)) fun x =>
    fee h cfg probe i act next c (tag (h k) a x) k p x
  let F := fun p => G ((maskOf p i).getD 0) (spend p i)
  have e := focus ns i (of_decide_eq_true go).2.2.1 F G (by
    intro p _ a hp
    simp [F,hp])
  refine Nat.le_trans (show _ ≤ mass (stocks w ns) F from ?_) ?_
  · apply Ticket.mass_mono_mem
    intro p mem
    unfold losses
    rw [mass_tapes]
    exact mass_mono _ (step_bound h cfg probe i act next c k p
      (by rw [stock_names ns p mem]; exact go))
  · rw [e,mass_swap,mass_swap (words (8*w)) (stocks w (ns.erase i)) (fun u p =>
        mass (words (Wd d w)) (fee h cfg probe i act next c u k p))]
    apply Nat.le_of_eq
    apply mass_congr
    intro p
    unfold G
    rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w))
      (fun u x => fee h cfg probe i act next c u k p x)]
    apply mass_congr
    intro x
    exact xor_mass (h k x) (fun u => fee h cfg probe i act next c u k p x)

include xu in
theorem advance_bound (ns : List Nat) (C : Nat)
    (ih : ∀ u reply names, joint keys names (tailCost hash cfg probe next c u reply) ≤
      C * size w names) :
    bad keys hash cfg probe (.step i act next) c ns ≤
      (price d w share keys.length * R d w ^ r + R d w * C) * size w ns := by
  cases go : valid cfg c ns i with
  | false =>
    have e : ∀ k, mass (stocks w ns) (fun p =>
        losses (hash k) cfg probe (.step i act next) c p) ≤ 0 := by
      intro k
      rw [← Nat.mul_zero (stocks w ns).length,← mass_const (stocks w ns) 0]
      apply Ticket.mass_mono_mem
      intro p hp
      simp only [losses,mass_tapes,fails,stock_names _ _ hp,go,Bool.false_eq_true,ite_false]
      simp [flag,mass_const]
    have ub := mass_mono keys e
    rw [mass_const,Nat.mul_zero] at ub
    exact Nat.le_trans ub (Nat.zero_le _)
  | true =>
    have le := mass_mono keys (fun k => isolate hash cfg probe i act next c k ns go)
    rw [mass_swap keys (words (8*w))] at le
    apply Nat.le_trans le
    have lb := mass_mono (words (8*w)) (fun u =>
      allowance_sum xu (ns.erase i) u (act u) i c (R d w ^ r) C
        (tailCost hash cfg probe next c u) (ih u))
    rw [mass_const,WC.words_length] at lb
    rw [size_erase w i ns (of_decide_eq_true go).2.2.1,Nat.mul_left_comm]
    exact lb
def transcript (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Policy d w m n → State w → Tape (Raw d w) n → Book d w × Pool w
  | _, .done _, s, .nil => ([],s.masks)
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let out := ideal i s.checks (spend s.masks i) (intact A u) x
      let ack := record out.1
      let z := transcript H cfg (next u ack) out.2 xs
      ((u,ack)::z.1,z.2)
    else ([],s.masks)

end Retry.Renewal.Live
