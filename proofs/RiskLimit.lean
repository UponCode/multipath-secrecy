import JointPrivacy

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
# Check budgets
The tape length remains r. The risk multiplier is the smaller of the
remaining receiver allowance and the remaining execution depth.
-/

def budget (cfg : Rules) (c n : Nat) :=
  match cfg.cfg.limit with
  | none => n
  | some b => min n (b-c)

theorem spend_one (cfg : Rules) (c n : Nat) (ns : List Nat) (i : Nat)
    (yes : valid cfg c ns i = true) :
    budget cfg c (n+1) = budget cfg (count c) n + 1 := by
  have ok := (of_decide_eq_true yes).2.2.2
  cases e : cfg.cfg.limit with
  | none => simp [budget,e]
  | some b =>
    simp [atLimit,e] at ok
    simp only [budget,e,count]
    omega

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

theorem step_at (q : Nat) (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (g : Rule d w) (ns : List Nat)
    (u : Pad w)
    (ih : ∀ a ls f, cost ks h cfg (next u a) (count c) ls f ≤
      q * total d w r ks.length ls) :
    joint ks ns (fun k p => mass (words (Wd d w)) (trial h cfg i c act next g u k p)) ≤
      (q+1) * total d w (r+1) ks.length ns := by
  cases keep : intact (act u) u with
  | false =>
    have le := mass_mono ks (fun k => mass_mono (stocks w ns)
      (missed h cfg i c act next g u keep k))
    simp only [mass_add,mass_const,mass_scale_left] at le
    apply Nat.le_trans le
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R d w)
      (ih none ns (later g u none))) _)
    unfold total size
    rw [Nat.add_mul,Nat.one_mul,Nat.pow_succ,Nat.add_comm]
    apply Nat.le_of_eq
    congr 1 <;> ac_rfl
  | true =>
    let T := fun a => tests h cfg (next u (reply a)) (count c) (later g u a)
    have eq : joint ks ns (fun k p => mass (words (Wd d w)) (trial h cfg i c act next g u k p)) =
        mass (words ((8*d+8*w)+8*w)) (fun o => joint ks (2*i::(2*i+1)::ns)
          (T (some (ackOf i o,Data.chunkOf o)))) := by
      rw [← Ledger.renewal_identity ks ns i c T]
      unfold joint trial
      simp only [keep,ideal,ite_true,record,strike,Option.isNone_some,
        Bool.false_and,Bool.false_or,T,tests]
    rw [eq]
    have le := mass_mono (words ((8*d+8*w)+8*w)) (fun o =>
      ih (some (ackOf (d := d) (w := w) i o)) (2*i::(2*i+1)::ns)
        (later g u (some (ackOf i o,Data.chunkOf o))))
    rw [mass_const,WC.words_length] at le
    apply Nat.le_trans le
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    unfold total
    rw [size_cons,size_cons,Nat.pow_succ,split_size]
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

theorem post_cap (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
    cost ks h cfg P c ns g ≤ budget cfg c r * total d w r ks.length ns := by
  induction P generalizing c ns g with
  | done =>
    unfold cost joint tests
    simp [mass_tapes_zero,lucky,flag,mass_const]
  | @step r i act next ih =>
    cases go : valid cfg c ns i with
    | false =>
      rw [skip_score _ _ _ _ _ _ _ _ go]
      simp [joint,mass_const]
    | true =>
      rw [spend_one cfg c r ns i go,regroup _ _ _ _ _ _ _ _ go]
      have le := mass_mono (words (8*w)) fun u =>
        step_at ks h cfg (budget cfg (count c) r) i c act next g (ns.erase i) u
          (fun a ls f => ih u a (count c) ls f)
      rw [mass_const,WC.words_length] at le
      apply Nat.le_trans le
      unfold total
      rw [size_erase w i ns (of_decide_eq_true go).2.2.1]
      unfold N
      exact Nat.le_of_eq (by ac_rfl)

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU keys hash share)

def charge (d w share len r q : Nat) := q * price d w share len * R d w ^ r

theorem quiet (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
    (go : valid cfg c ns i = false) :
    bad ks h cfg false (.step i act next) c ns ≤ 0 := by
  have e : ∀ k, mass (stocks w ns) (fun p =>
      losses (h k) cfg false (.step i act next) c p) ≤ 0 := by
    intro k
    rw [← Nat.mul_zero (stocks w ns).length,← mass_const (stocks w ns) 0]
    apply Ticket.mass_mono_mem
    intro p hp
    simp only [losses,mass_tapes,fails,stock_names _ _ hp,go,Bool.false_eq_true,ite_false]
    simp [flag,mass_const]
  have ub := mass_mono ks e
  rw [mass_const,Nat.mul_zero] at ub
  exact ub

include xu in
theorem frame_cap (P : Tree d w m r) (c : Nat) (ns : List Nat) :
    R d w * bad keys hash cfg false P c ns ≤
      charge d w share keys.length r (budget cfg c r) * size w ns := by
  induction P generalizing c ns with
  | done g =>
    have e := terminal xu cfg false (m := m) g c ns
    simp only [slots,Bool.false_eq_true,ite_false,Nat.zero_mul] at e
    rw [Nat.eq_zero_of_le_zero e,Nat.mul_zero]
    exact Nat.zero_le _
  | @step r i act next ih =>
    cases go : valid cfg c ns i with
    | false =>
      rw [Nat.eq_zero_of_le_zero (quiet keys hash cfg i c act next ns go),Nat.mul_zero]
      exact Nat.zero_le _
    | true =>
      let C := charge d w share keys.length r (budget cfg (count c) r)
      have cancel : R d w * (C / R d w) = C := by
        apply Nat.mul_div_cancel'
        unfold C charge
        cases r with
        | zero =>
          cases e : cfg.cfg.limit <;> simp [budget,e]
        | succ r =>
          rw [Nat.pow_succ,← Nat.mul_assoc]
          exact Nat.dvd_mul_left _ _
      have weak : ∀ u reply names, joint keys names (tailCost hash cfg false next c u reply) ≤
          (C / R d w) * size w names := by
        intro u reply names
        apply Nat.le_of_mul_le_mul_left _ (show 0 < R d w from Nat.pow_pos (by decide))
        rw [← Nat.mul_assoc,cancel]
        exact ih u reply (count c) names
      have b := advance_bound xu cfg false i act next c ns _ weak
      apply Nat.le_trans (Nat.mul_le_mul_left _ b)
      rw [cancel,spend_one cfg c r ns i go]
      unfold C charge
      rw [Nat.succ_mul,Nat.pow_succ']
      simp only [Nat.mul_add,Nat.add_mul]
      exact Nat.le_of_eq (by ac_rfl)

theorem late_cap (ks : List K) (h : K → Hash d w) (cfg : Rules)
    (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
    N w * tally ks h cfg P c ns g ≤
      N w * bad ks h cfg false P c ns + budget cfg c r * total d w r ks.length ns := by
  apply Nat.le_trans _ (Nat.add_le_add_left (post_cap ks h cfg P c ns g) _)
  unfold tally bad cost tests losses joint
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro k
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro p
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono
  intro xs
  unfold fault
  cases fails (h k) cfg false P ⟨p,c⟩ xs <;> cases lucky (h k) cfg P ⟨p,c⟩ xs g <;> simp [flag]

include xu in
theorem joint_limit (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
    N w * R d w * tally keys hash cfg P c ns g ≤
      (2 * budget cfg c r * R d w + budget cfg c r * N w) * total d w r keys.length ns := by
  apply fee_add _ _ _ _ _ _ (late_cap keys hash cfg P c ns g)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (frame_cap cfg xu P c ns))
  apply Nat.le_of_eq
  unfold charge price total
  have same : keys.length = share * N w := xu.1
  rw [same]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

def quota (conf : Config) (c r : Nat) := budget (wire conf) c r

def volume (d w r len : Nat) := total d w r len Octet.up

def overhead (d w r len n : Nat) :=
  (2*n*R d w+n*N w) * volume d w r len

include xu in
theorem network_auth (P : Net d w m label [] r) (conf : Config) (hl : label.length = 8)
    (c : Nat) :
    N w * R d w * errors keys hash conf P c Octet.up ≤
      overhead d w r keys.length (quota conf c r) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (auth_reduction keys hash P conf hl c))
  exact joint_limit (wire conf) xu (compile P []) c Octet.up (ballot P)

include xu in
theorem network_replace (P : Net d w m label [] r) (conf : Config) (hl : label.length = 8)
    (c : Nat) (test : Test K d w) (a b : Bool) :
    let value := score keys hash conf P c test false
    N w * R d w * value a ≤ N w * R d w * value b +
      (draws d w r).length * (2 * overhead d w r keys.length (quota conf c r)) :=
  stretch _ _ _ _ _ _
    (both_ways keys hash conf P c test hl a b)
    (joint_limit (wire conf) xu (compile P []) c Octet.up (ballot P))

/-- 1024-byte payload, 16-byte verification, ACK and renewal fields.
Use the first 8831 bits from a uniform 1104-byte key. -/
def wideHash (key : Bytes) : Hash 1024 16 :=
  Toeplitz.hash 128 (keyBits 8831 key)

theorem wide_xu : AuthRound.ExactXU (byteKeys 1104) wideHash (2^1 * 2^8703) :=
  byte_xu 1104 8703 128 1 rfl

/-- m=1 is the two-route 128-bit evaluation profile.
m=2 is the three-route 128-bit case. -/
theorem wide_auth (P : Net 1024 16 m label [] r) (conf : Config)
    (hl : label.length = 8) (c : Nat) :
    N 16 * R 1024 16 * errors (byteKeys 1104) wideHash conf P c Octet.up ≤
      overhead 1024 16 r (byteKeys 1104).length (quota conf c r) :=
  network_auth wide_xu P conf hl c

theorem wide_replace (P : Net 1024 16 m label [] r) (conf : Config) (hl : label.length = 8)
    (c : Nat) (test : Test Bytes 1024 16) (a b : Bool) :
    let value := score (byteKeys 1104) wideHash conf P c test false
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (draws 1024 16 r).length * (2 * overhead 1024 16 r (byteKeys 1104).length (quota conf c r)) :=
  network_replace wide_xu P conf hl c test a b

theorem wide_positive (n : Nat) :
    0 < (draws 1024 16 n).length * volume 1024 16 n (byteKeys 1104).length :=
  Nat.mul_pos (Ledger.draws_positive n) (positive_draws _ (byte_positive _) _)

end Retry.Renewal.Post
