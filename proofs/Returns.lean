import ReserveView

set_option autoImplicit false

namespace Retry.Renewal.Returns
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

/-- Alice considers one matching-name candidate or gets nothing.
The candidate may depend on Bob's actual reply, including its absence. -/
structure Turn (d w m : Nat) where
  action : Action d w m
  back : Option Bytes → Option (Pad w)

def token (x : Raw d w) : Pad w := (legitimate 0 x).1.ack

def guessed (u : Pad w) (t : Turn d w m) (x : Raw d w) : Bool :=
  !intact t.action u && decide (t.back none = some (token x))

def hazard (H : Hash d w) (u : Pad w) (t : Turn d w m) (x : Raw d w) :=
  anomalous H u t.action x || guessed u t x

theorem one_token (a : Pad w) :
    N w * mass (words (Wd d w)) (fun x =>
      if token (d := d) x = a then 1 else 0) = R d w := by
  rw [split_raw]
  simp only [token,legitimate,fields,mass_const,WC.words_length]
  rw [KeyGrowth.mass_split (g := 8*d+8*w) (w := 8*w)]
  simp only [Data.confOf,KeyGrowth.padOf_joinKey,mass_scale_left,one_word,
    mass_const,WC.words_length,Nat.mul_one]
  unfold N R Wd
  simp only [Nat.pow_add]
  ac_rfl

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU keys hash share)

include xu in
theorem hazard_cost (u : Pad w) (t : Turn d w m) :
    mass keys (fun k => mass (words (Wd d w)) (fun x => flag (hazard (hash k) u t x))) ≤
      price d w share keys.length + R d w * share := by
  let a := (t.back none).getD 0
  have point (k : K) (x : Raw d w) :
      flag (hazard (hash k) u t x) ≤ flag (anomalous (hash k) u t.action x) +
        (if token x = a then 1 else 0) := by
    cases b : anomalous (hash k) u t.action x
    · cases h : t.back none with
      | none => simp [flag,hazard,guessed,h,b]
      | some y =>
        by_cases e : token x = y
        · simp [flag,hazard,guessed,h,b,a,e]; split <;> omega
        · simp [flag,hazard,guessed,h,b,Ne.symm e]
    · simp [flag,hazard,b]
  apply Nat.le_trans (mass_mono keys (fun k => mass_mono _ (point k)))
  simp only [mass_add]
  apply Nat.add_le_add (round_charge xu u t.action)
  have e := one_token (d := d) a
  unfold N at e
  rw [mass_const,xu.1,Nat.mul_assoc,e,Nat.mul_comm]
  exact Nat.le_refl _

/-- Uniform cost to cover the suffix if this transition diverges. -/
def allowance (u : Pad w) (A : Turn d w m) (i c Z : Nat)
    (T : Option Bytes → K → Pool w → Nat) (h : K → Hash d w) (k : K) (p : Pool w)
    (x : Raw d w) :=
  let out := ideal i c p (intact A.action u) x
  flag (hazard (h k) u A x) * Z + T (observeStep out.1) k out.2.masks

include xu in
theorem allowance_sum (ns : List Nat) (u : Pad w) (A : Turn d w m) (i c Z C : Nat)
    (T : Option Bytes → K → Pool w → Nat)
    (ih : ∀ r ns, joint keys ns (T r) ≤ C * size w ns) :
    joint keys ns (fun k p => mass (words (Wd d w))
      (allowance u A i c Z T hash k p)) ≤
      ((price d w share keys.length + R d w * share) * Z + R d w * C) * size w ns := by
  unfold joint
  unfold allowance
  simp only [mass_add]
  rw [Nat.add_mul]
  apply Nat.add_le_add _ (ideal_tail keys ns i c (intact A.action u) T C ih)
  simp only [mass_const,mass_scale,mass_scale_left]
  rw [Nat.mul_comm _ (size w ns)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hazard_cost xu u A))

/-- A plan has a finite checking horizon, not a fixed delivery order.
It chooses a live name, sees its masked tag, and picks one complete tuple.
The return channel has one try per refusal. The next plan sees this tag and the confirmation frame (or refusal).
A leaf may name a remaining mask and make one guess. -/
inductive Tree (d w m : Nat) : Nat → Type where
  | done (guess : Option (Nat × Pad w)) : Tree d w m 0
  | step {r : Nat} (i : Nat) (act : Pad w → Turn d w m)
      (next : Pad w → Option Bytes → Tree d w m r) : Tree d w m (r+1)

/-- The event is the first disagreement of the *actual* local decision
or successor state with the ideal, also counting a successful false ACK or optional terminal guess.
An invalid name or exhausted counter ends this experiment. -/
def fails (H : Hash d w) (cfg : Rules) (probe : Bool) :
    {r : Nat} → Tree d w m r → State w → Tape (Raw d w) r → Bool
  | _, .done g, s, .nil => hit probe s.masks g
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let got := execute H cfg s i (A.action.body x)
      let want := ideal i s.checks (spend s.masks i) (intact A.action u) x
      if snapshot got = snapshot want ∧ guessed u A x = false then
        fails H cfg probe (next u (observeStep got.1)) got.2 xs
      else true
    else false

variable {r : Nat}

def losses (H : Hash d w) (cfg : Rules) (probe : Bool)
    (P : Tree d w m r) (c : Nat) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs => flag (fails H cfg probe P ⟨p,c⟩ xs)

def bad (ks : List K) (h : K → Hash d w) (cfg : Rules) (probe : Bool)
    (P : Tree d w m r) (c : Nat) (ns : List Nat) :=
  joint ks ns (fun k p => losses (h k) cfg probe P c p)


variable (h : K → Hash d w) (cfg : Rules) (probe : Bool)
  (i : Nat) (act : Pad w → Turn d w m)
  (next : Pad w → Option Bytes → Tree d w m r) (c : Nat)

def tailCost (u : Pad w) (reply : Option Bytes) (k : K) (p : Pool w) :=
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
  cases e : hazard (h k) u (act u) x with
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
    have he := e
    simp only [hazard,Bool.or_eq_false_iff] at he
    have eq := actual_step (h k) u (act u).action x ⟨p,c⟩ cfg i cond.2.1 cond.2.2.2 ha he.1
    simp only [fails,go,ite_true]
    unfold fee allowance
    rw [e]
    simp only [flag,Bool.false_eq_true,ite_false,Nat.zero_mul,Nat.zero_add]
    change mass _ (fun xs => flag (if snapshot (execute (h k) cfg ⟨p,c⟩ i ((act u).action.body x)) =
      snapshot (ideal i c (spend p i) (intact (act u).action u) x) ∧ guessed u (act u) x = false then
        fails (h k) cfg probe (next u (observeStep (execute (h k) cfg ⟨p,c⟩ i
          ((act u).action.body x)).1)) (execute (h k) cfg ⟨p,c⟩ i ((act u).action.body x)).2 xs
        else true)) ≤ _
    rw [eq]
    simp only [he.2,true_and,ite_true]
    cases e' : intact (act u).action u <;> exact Nat.le_refl _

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
      ((price d w share keys.length + R d w * share) * R d w ^ r + R d w * C) * size w ns := by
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

def cost (d w share keyCount r : Nat) (probe : Bool) :=
  (r * (price d w share keyCount + R d w * share) + R d w * slots probe share) * R d w ^ r

include xu in
theorem generations (P : Tree d w m r) (ns : List Nat) :
    R d w * bad keys hash cfg probe P c ns ≤
      cost d w share keys.length r probe * size w ns := by
  induction P generalizing c ns with
  | done g =>
    simp only [cost,Nat.zero_mul,Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc]
    have b := terminal (m := m) xu cfg probe g c ns
    simp only [Renewal.bad,Renewal.losses,WC.tapes,mass] at b
    simp only [bad,losses,WC.tapes,mass]
    exact Nat.mul_le_mul_left _ b
  | @step r i act next ih =>

    have cancel : R d w * (cost d w share keys.length r probe / R d w) =
        cost d w share keys.length r probe := by
      apply Nat.mul_div_cancel'
      cases r with
      | zero =>
        simp only [cost,Nat.zero_mul,Nat.zero_add,Nat.pow_zero,Nat.mul_one]
        exact Nat.dvd_mul_right _ _
      | succ r =>
        unfold cost
        rw [Nat.pow_succ,← Nat.mul_assoc]
        exact Nat.dvd_mul_left _ _
    have weak : ∀ u reply names, joint keys names (tailCost hash cfg probe next c u reply) ≤
        (cost d w share keys.length r probe / R d w) * size w names := by
      intro u reply names
      apply Nat.le_of_mul_le_mul_left _ (show 0 < R d w from Nat.pow_pos (by decide))
      rw [← Nat.mul_assoc,cancel]
      exact ih u reply (count c) names
    have b := advance_bound xu cfg probe i act next c ns _ weak
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [cancel]
    unfold cost
    rw [Nat.succ_mul,Nat.pow_succ']
    simp only [Nat.mul_add,Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)
theorem normalize (len share : Nat) (eq : len = share * N w) (ns : List Nat) :
    N w * (cost d w share len r probe * size w ns) =
      ((2*r + extra probe) * R d w + r * N w) * total d w r len ns := by
  rw [eq]
  have e : slots probe share = extra probe * share := by
    cases probe <;> simp [extra,slots]
  unfold cost price total
  rw [Nat.mul_comm 2 r,Nat.mul_two]
  rw [e]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

include xu in
theorem rate (P : Tree d w m r) (ns : List Nat) :
    N w * R d w * bad keys hash cfg probe P c ns ≤
      ((2*r + extra probe) * R d w + r * N w) * total d w r keys.length ns := by
  rw [Nat.mul_assoc,← normalize probe _ _ xu.1]
  exact Nat.mul_le_mul_left _ (generations xu cfg probe c P ns)

/-- Eight independent initial masks. With one optional guess the
bound is (2r+1)/2^64 + r/2^8448; without it, 2r/2^64 + r/2^8448. -/
theorem pilot3_renewal (cfg : Config) (P : Tree 1024 8 2 r) :
    2^64 * 2^8448 * bad (byteKeys 1064) pilot3Hash (wire cfg) probe P c Octet.up ≤
      ((2*r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
    have b := rate pilot3_xu (wire cfg) probe c P Octet.up
    unfold N R at b
    simp only [show Wd 1024 8 = 8448 by decide,show 8*8 = 64 by decide] at b
    exact b


end Retry.Renewal.Returns
