import LivePolicy

set_option autoImplicit false

namespace Retry.Renewal.Live
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)
open Ledger (Book Entry record reply Chunk)
variable {d w m r : Nat} {K : Type}

open Post (Rule strike later one_late fee_add budget spend_one charge quota overhead volume wideHash wide_xu)

/-!
# Error budget with online observations
Each rejected step can receive a single candidate computed from the entire
ideal book. Accepted entries, including their payloads, may already have
affected all later choices in that book.
-/
def lucky (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Policy d w m n → State w → Tape (Raw d w) n → Rule d w → Bool
  | _, .done _, _, .nil, _ => false
  | _, .step i act next, s, .cons x xs, g =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let out := ideal i s.checks (spend s.masks i) (intact (act u) u) x
      let e := record out.1
      let P := next u e
      let tail := (transcript H cfg P out.2 xs).1
      strike g u e x tail || lucky H cfg P out.2 xs (later g u e)
    else false

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

def tests (P : Policy d w m r) (c : Nat) (g : Rule d w) (k : K) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    N w * flag (lucky (h k) cfg P ⟨p,c⟩ xs g)

def cost (P : Policy d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :=
  joint ks ns (tests h cfg P c g)

def trial (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (g : Rule d w)
    (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let e := record out.1
  let P := next u e
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let tail := (transcript (h k) cfg P out.2 xs).1
    N w * flag (strike g u e x tail || lucky (h k) cfg P out.2 xs (later g u e))

theorem regroup (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (ns : List Nat)
    (go : valid cfg c ns i = true) (g : Rule d w) :
    cost ks h cfg (.step i act next) c ns g =
      mass (words (8*w)) (fun u => joint ks (ns.erase i) (fun k p =>
        mass (words (Wd d w)) (trial h cfg i c act next g u k p))) := by
  unfold cost joint
  rw [mass_swap (words (8*w)) ks]
  apply mass_congr
  intro k
  let G := fun (a : Pad w) (p : Pool w) => mass (words (Wd d w)) fun x =>
    trial h cfg i c act next g (tag (h k) a x) k p x
  rw [focus ns i (of_decide_eq_true go).2.2.1 _ G (by
    intro p hp a ha
    unfold tests G
    rw [mass_tapes]
    apply mass_congr
    intro x
    simp only [lucky,stock_names ns p hp,go,ite_true,ha,Option.getD_some]
    unfold trial
    cases keep : intact (act (tag (h k) a x)) (tag (h k) a x) <;> rfl)]
  rw [mass_swap,mass_swap (words (8*w)) (stocks w (ns.erase i)) (fun u p =>
        mass (words (Wd d w)) (trial h cfg i c act next g u k p))]
  apply mass_congr
  intro p
  unfold G
  rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w))
    (fun u x => trial h cfg i c act next g u k p x)]
  apply mass_congr
  intro x
  exact xor_mass (h k x) (fun u => trial h cfg i c act next g u k p x)

theorem skip_score (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (ns : List Nat)
    (stop : valid cfg c ns i = false) (g : Rule d w) :
    cost ks h cfg (.step i act next) c ns g =
      R d w ^ (r+1) * joint ks ns (fun _ (_ : Pool w) => 0) := by
  unfold cost joint
  rw [← mass_scale_left]
  apply mass_congr
  intro k
  rw [← mass_scale_left]
  unfold mass
  rw [List.map_congr_left (g := fun p => R d w ^ (r+1) * 0) (by
    intro p hp
    change tests h cfg (.step i act next) c g k p = _
    simp only [tests,mass_tapes,lucky,stock_names ns p hp,stop,
      Bool.false_eq_true,ite_false,mass_const,WC.words_length,WC.tapes_length]
    simp [flag])]

theorem missed (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (g : Rule d w)
    (u : Pad w) (bad : intact (act u) u = false) (k : K) (p : Pool w) :
    mass (words (Wd d w)) (trial h cfg i c act next g u k p) ≤
      R d w ^ (r+1) + R d w * tests h cfg (next u none) (count c) (later g u none) k p := by
  unfold trial
  rw [mass_swap]
  rw [show R d w ^ (r+1) =
    mass (WC.tapes (words (Wd d w)) r) (fun _ => R d w) by
      rw [mass_const,WC.tapes_length,WC.words_length,Nat.pow_succ]; rfl]
  unfold tests
  rw [← mass_scale_left,← mass_add]
  apply mass_mono
  intro xs
  let P := next u none
  let ys := (transcript (h k) cfg P ⟨p,count c⟩ xs).1
  let rest := lucky (h k) cfg P ⟨p,count c⟩ xs (later g u none)
  have step (x : Raw d w) :
      N w * flag (strike g u none x ys || rest) ≤
        N w * flag (strike g u none x ys) + N w * flag rest := by
    cases strike g u none x ys <;> cases rest <;> simp [flag]
  have le := mass_mono (words (Wd d w)) step
  rw [mass_add,mass_const,WC.words_length] at le
  simp only [bad,ideal,Bool.false_eq_true,ite_false,record]
  exact Nat.le_trans le (Nat.add_le_add_right (one_late g u ys) _)

def fault (H : Hash d w) (cfg : Rules) (P : Policy d w m r) (s : State w)
    (xs : Tape (Raw d w) r) (g : Rule d w) :=
  fails H cfg false P s xs || lucky H cfg P s xs g

def tally (ks : List K) (h : K → Hash d w) (cfg : Rules)
    (P : Policy d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :=
  joint ks ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (fault (h k) cfg P ⟨p,c⟩ xs g)

theorem step_at (q : Nat) (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (g : Rule d w) (ns : List Nat)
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
    let T := fun a => tests h cfg (next u a) (count c) (later g u a)
    have eq : joint ks ns (fun k p => mass (words (Wd d w)) (trial h cfg i c act next g u k p)) =
        mass (words ((8*d+8*w)+8*w)) (fun o => joint ks (2*i::(2*i+1)::ns)
          (T (some (ackOf i o,Data.chunkOf o)))) := by
      rw [← Ledger.renewal_identity ks ns i c T]
      unfold joint trial
      simp only [keep,ideal,ite_true,record,strike,Option.isNone_some,
        Bool.false_and,Bool.false_or,T,tests]
    rw [eq]
    have le := mass_mono (words ((8*d+8*w)+8*w)) (fun o =>
      ih (some (ackOf (d := d) (w := w) i o,Data.chunkOf o)) (2*i::(2*i+1)::ns)
        (later g u (some (ackOf i o,Data.chunkOf o))))
    rw [mass_const,WC.words_length] at le
    apply Nat.le_trans le
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    unfold total
    rw [size_cons,size_cons,Nat.pow_succ,split_size]
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

theorem post_cap (P : Policy d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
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

theorem quiet (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (ns : List Nat)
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
theorem frame_cap (P : Policy d w m r) (c : Nat) (ns : List Nat) :
    R d w * bad keys hash cfg false P c ns ≤
      charge d w share keys.length r (budget cfg c r) * size w ns := by
  induction P generalizing c ns with
  | done g =>
    have e : bad keys hash cfg false (Policy.done (d := d) (m := m) g) c ns ≤ slots false share * size w ns :=
      by cases g <;> simp [bad,losses,joint,mass_tapes_zero,fails,hit,flag,mass_const,slots]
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
    (P : Policy d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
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
theorem joint_limit (P : Policy d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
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

end Retry.Renewal.Live
