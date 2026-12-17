import DeferredAck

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

/-!
# Retrospective guesses
The candidate for each refusal can be selected after seeing the *entire*
ideal book. This includes later successes, tags, ACKs and even accepted
chunks. In a refusal the current raw word is absent from the whole suffix
once its masked tag is fixed. This argument applies before conditioning on
the absence of earlier errors.
-/

abbrev Rule (d w : Nat) := Book d w → Nat → Option (Pad w)

def later (g : Rule d w) (u : Pad w) (e : Entry d w) : Rule d w :=
  fun tail j => g ((u,e)::tail) (j+1)

def strike (g : Rule d w) (u : Pad w) (e : Entry d w) (x : Raw d w)
    (tail : Book d w) : Bool :=
  e.isNone && decide (g ((u,e)::tail) 0 = some (Returns.token x))

def lucky (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → Rule d w → Bool
  | _, .done _, _, .nil, _ => false
  | _, .step i act next, s, .cons x xs, g =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let out := ideal i s.checks (spend s.masks i) (intact (act u) u) x
      let e := record out.1
      let P := next u (reply e)
      let tail := (Ledger.transcript H cfg P out.2 xs).1
      strike g u e x tail || lucky H cfg P out.2 xs (later g u e)
    else false

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

def tests (P : Tree d w m r) (c : Nat) (g : Rule d w) (k : K) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    N w * flag (lucky (h k) cfg P ⟨p,c⟩ xs g)

def cost (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :=
  joint ks ns (tests h cfg P c g)

def trial (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (g : Rule d w)
    (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let e := record out.1
  let P := next u (reply e)
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let tail := (Ledger.transcript (h k) cfg P out.2 xs).1
    N w * flag (strike g u e x tail || lucky (h k) cfg P out.2 xs (later g u e))

theorem regroup (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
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
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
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

theorem one_late (g : Rule d w) (u : Pad w) (ys : Book d w) :
    mass (words (Wd d w)) (fun x => N w * flag (strike g u none x ys)) ≤ R d w := by
  cases e : g ((u,none)::ys) 0 with
  | none => simp [strike,e,flag,mass_const]
  | some v =>
    rw [mass_scale_left,← Returns.one_token (d := d) v]
    apply Nat.le_of_eq
    congr 1
    apply mass_congr
    intro x
    simp [strike,e,flag,eq_comm]

theorem missed (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (g : Rule d w)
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
  let ys := (Ledger.transcript (h k) cfg P ⟨p,count c⟩ xs).1
  let rest := lucky (h k) cfg P ⟨p,count c⟩ xs (later g u none)
  have step (x : Raw d w) :
      N w * flag (strike g u none x ys || rest) ≤
        N w * flag (strike g u none x ys) + N w * flag rest := by
    cases strike g u none x ys <;> cases rest <;> simp [flag]
  have le := mass_mono (words (Wd d w)) step
  rw [mass_add,mass_const,WC.words_length] at le
  simp only [bad,ideal,Bool.false_eq_true,ite_false,record,reply,Option.map_none]
  exact Nat.le_trans le (Nat.add_le_add_right (one_late g u ys) _)

theorem step_cost (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (g : Rule d w) (ns : List Nat)
    (u : Pad w)
    (ih : ∀ a ls f, cost ks h cfg (next u a) (count c) ls f ≤
      r * total d w r ks.length ls) :
    joint ks ns (fun k p => mass (words (Wd d w)) (trial h cfg i c act next g u k p)) ≤
      (r+1) * total d w (r+1) ks.length ns := by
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
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ r))
    unfold total
    rw [size_cons,size_cons,Nat.pow_succ,split_size]
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

theorem post_bound (P : Tree d w m r) (c : Nat) (ns : List Nat) (g : Rule d w) :
    cost ks h cfg P c ns g ≤ r * total d w r ks.length ns := by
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
      rw [regroup _ _ _ _ _ _ _ _ go]
      have le := mass_mono (words (8*w)) fun u =>
        step_cost ks h cfg i c act next g (ns.erase i) u
          (fun a ls f => ih u a (count c) ls f)
      rw [mass_const,WC.words_length] at le
      apply Nat.le_trans le
      unfold total
      rw [size_erase w i ns (of_decide_eq_true go).2.2.1]
      unfold N
      exact Nat.le_of_eq (by ac_rfl)

end Retry.Renewal.Post
