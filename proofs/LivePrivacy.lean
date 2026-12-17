import LiveNetwork

set_option autoImplicit false

namespace Retry.Renewal.Live
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)
open Ledger (Book Entry record reply Chunk)
variable {d w m r : Nat} {K : Type}

open Post (Slot Move publicTag gate act stamp chosen solo_fixed vote allowed privateRow Aligned
  align_gate align_next stage retained feed remaining segment_exact Rule strike later Ballot Pay
  localPay remotePay credited tl no_unbacked PairView quota overhead wideHash wide_xu)
open Returns (Cache names Frontier)
variable {label : Bytes} {start : Cache d w}

/-!
# Replacement during an adaptive run
An offset is applied before the next policy executes. In the ideal game
the joint count is invariant under every fixed offset schedule.
Independent uniform offsets implement fresh blocks (fresh_step).
A refusal consumes a slot and exposes no block. This is a source game,
not a proof of the grant API, rollback protection or an external cipher.
-/
namespace Ideal

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

def testCount (P : Policy d w m r) (c : Nat) (F : Ledger.Test K d w)
    (k : K) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let z := transcript (h k) cfg P ⟨p,c⟩ xs
    F z.1 k z.2

def score (P : Policy d w m r) (c : Nat) (ns : List Nat) (F : Ledger.Test K d w) :=
  joint ks ns (testCount h cfg P c F)
def valueOf (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (F : Ledger.Test K d w)
    (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let a := record out.1
  testCount h cfg (next u a) (count c) (Ledger.prepend u a F) k out.2.masks

theorem regroup (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (ns : List Nat)
    (go : valid cfg c ns i = true) (F : Ledger.Test K d w) :
    score ks h cfg (.step i act next) c ns F =
      mass (words (8*w)) (fun u => joint ks (ns.erase i) (fun k p =>
        mass (words (Wd d w)) (valueOf h cfg i c act next F u k p))) := by
  unfold score joint
  rw [mass_swap (words (8*w)) ks]
  apply mass_congr
  intro k
  let G := fun (a : Pad w) (p : Pool w) => mass (words (Wd d w)) fun x =>
    valueOf h cfg i c act next F (tag (h k) a x) k p x
  rw [focus ns i (of_decide_eq_true go).2.2.1 _ G (by
    intro p hp a ha
    unfold testCount G
    rw [mass_tapes]
    apply mass_congr
    intro x
    simp only [transcript,stock_names ns p hp,go,ite_true,ha,Option.getD_some]
    unfold valueOf
    cases keep : intact (act (tag (h k) a x)) (tag (h k) a x) <;> rfl)]
  rw [mass_swap,mass_swap (words (8*w)) (stocks w (ns.erase i)) (fun u p =>
        mass (words (Wd d w)) (valueOf h cfg i c act next F u k p))]
  apply mass_congr
  intro p
  unfold G
  rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w))
    (fun u x => valueOf h cfg i c act next F u k p x)]
  apply mass_congr
  intro x
  exact xor_mass (h k x) (fun u => valueOf h cfg i c act next F u k p x)

theorem skip_score (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Policy d w m r) (ns : List Nat)
    (stop : valid cfg c ns i = false) (F : Ledger.Test K d w) :
    score ks h cfg (.step i act next) c ns F =
      R d w ^ (r+1) * joint ks ns (F []) := by
  unfold score joint
  rw [← mass_scale_left]
  apply mass_congr
  intro k
  rw [← mass_scale_left]
  unfold mass
  rw [List.map_congr_left (g := fun p => R d w ^ (r+1) * F [] k p) (by
    intro p hp
    change testCount h cfg (.step i act next) c F k p = _
    simp only [testCount,mass_tapes,transcript,stock_names ns p hp,stop,
      Bool.false_eq_true,ite_false,mass_const,WC.words_length,WC.tapes_length]
    unfold R
    rw [Nat.pow_succ',Nat.mul_assoc])]



/-- A per-slot offset changes both the feedback and the final copy.
The transformed policy reaches the continuation chosen on the changed
block, even if it selects an entirely different next name. -/
def steer : {n : Nat} → Policy d w m n → (Nat → Chunk d w) → Policy d w m n
  | _, .done g, _ => .done g
  | _, .step j act next, f => .step j act fun u e =>
    steer (next u (Ledger.flip (f 0) e)) (fun i => f (i+1))

theorem uniform (P : Policy d w m r) (c : Nat) (ns : List Nat)
    (f : Nat → Chunk d w) (F : Ledger.Test K d w) :
    score ks h cfg (steer P f) c ns (Ledger.shifted f F) = score ks h cfg P c ns F := by
  induction P generalizing c ns f F with
  | done g =>
    unfold score testCount
    simp only [mass_tapes_zero,steer,transcript,Ledger.shifted,Ledger.twist]
  | step i act next ih =>
    rw [steer]
    cases go : valid cfg c ns i with
    | false =>
      rw [skip_score _ _ _ _ _ _ _ _ go,skip_score _ _ _ _ _ _ _ _ go]
      rfl
    | true =>
      rw [regroup _ _ _ _ _ _ _ _ go,regroup _ _ _ _ _ _ _ _ go]
      apply mass_congr
      intro u
      let T := fun a => testCount h cfg (next u a) (count c) (Ledger.prepend u a F)
      let U := fun a => testCount h cfg
        (steer (next u (Ledger.flip (f 0) a)) (fun j => f (j+1))) (count c) (Ledger.prepend u a (Ledger.shifted f F))
      refine Eq.trans (Ledger.next_equal ks i c (ns.erase i) (intact (act u) u)
        U (fun a => T (Ledger.flip (f 0) a)) ?_)
        (Ledger.next_flip ks i c (ns.erase i) (intact (act u) u) (f 0) T)
      intro a names
      exact ih u (Ledger.flip (f 0) a) (count c) names (fun j => f (j+1)) (Ledger.prepend u (Ledger.flip (f 0) a) F)
end Ideal

def steerNet : {b : Cache d w} → {n : Nat} → Net d w m label b n →
    (Nat → Chunk d w) → Net d w m label b n
  | _, _, .done, _ => .done
  | _, _, .step j a next, f => .step j a fun u e =>
    steerNet (next u (Ledger.flip (f 0) e)) (fun i => f (i+1))

theorem compiled (P : Net d w m label start r) (prev : List (Slot w))
    (f : Nat → Chunk d w) :
    compile (steerNet P f) prev = Ideal.steer (compile P prev) f := by
  induction P generalizing prev f with
  | done => rfl
  | step j a next ih =>
    simp only [steerNet,compile,Ideal.steer,Ledger.reply_flip,ih]

theorem trace_shift (P : Net d w m label start r) (book : Book d w)
    (f : Nat → Chunk d w) :
    logOf (steerNet P f) book = logOf P (Ledger.twist f book) := by
  induction P generalizing book f with
  | done => rfl
  | step j a next ih =>
    cases book with
    | nil => rfl
    | cons p ys =>
      obtain ⟨u,e⟩ := p
      simp only [steerNet,logOf,Ledger.twist,Ledger.reply_flip,ih]

def shade (f : Nat → Chunk d w) : Pay d w → Pay d w
  | [] => []
  | a::xs => (a.map (fun z => f 0 ^^^ z))::shade (fun i => f (i+1)) xs

def exhibit (f : Nat → Chunk d w) (v : PairView d w) : PairView d w :=
  (Ledger.twist f v.1,shade f v.2.1,v.2.2)

theorem shade_pay (book : Book d w) (v : Ballot w) (f : Nat → Chunk d w) :
    shade f (remotePay book v) = remotePay (Ledger.twist f book) v := by
  induction book generalizing f v with
  | nil => rfl
  | cons p ys ih =>
    obtain ⟨u,e⟩ := p
    cases e with
    | none => simp [remotePay,shade,credited,Ledger.twist,Ledger.flip,ih]
    | some z =>
      obtain ⟨a,b⟩ := z
      simp [remotePay,shade,credited,Ledger.twist,Ledger.flip,ih]


theorem exhibit_build (P : Net d w m label start r) (book : Book d w)
    (p : Pool w) (f : Nat → Chunk d w) :
    exhibit f (build (steerNet P f) book p) = build P (Ledger.twist f book) p := by
  simp only [build,exhibit,shade_pay,ballot,trace_shift]

variable (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Net d w m label [] r) (c : Nat) (T : Post.Test K d w)

def game (f : Nat → Chunk d w) (spec : Bool) :=
  joint ks Octet.up fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let Q := steerNet P f
    let v := if spec then reference (h k) cfg Q ⟨p,c⟩ xs else real (h k) cfg Q ⟨p,c⟩ xs
    flag (T (exhibit f v) k)

theorem ideal_exact (f : Nat → Chunk d w) :
    game ks h cfg P c T f true =
      Ideal.score ks h (wire cfg) (compile P []) c Octet.up
        (fun book k p => flag (T (build P book p) k)) := by
  rw [← Ideal.uniform _ _ _ _ _ _ f,← compiled]
  unfold game Ideal.score joint Ideal.testCount
  simp only [ite_true,reference,exhibit_build,Ledger.shifted]

theorem compare (hl : label.length = 8) (f : Nat → Chunk d w) (a b : Bool) :
    game ks h cfg P c T f a ≤ game ks h cfg P c T f b +
      tally ks h (wire cfg) (compile (steerNet P f) []) c Octet.up (ballot (steerNet P f)) := by
  unfold game tally joint
  rw [← mass_add]
  apply mass_mono
  intro k
  rw [← mass_add]
  apply Ticket.mass_mono_mem
  intro p hp
  have front : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]
    exact Returns.roots
  rw [← mass_add]
  apply mass_mono
  intro xs
  cases e : fault (h k) (wire cfg) (compile (steerNet P f) []) ⟨p,c⟩ xs
      (ballot (steerNet P f)) with
  | false =>
    dsimp only
    rw [coupled _ _ _ hl _ _ front e,ite_self,ite_self]
    exact Nat.le_add_right _ _
  | true =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact (show ∀ q, flag q ≤ flag true by intro q; cases q <;> decide) _

theorem pair_bound (hl : label.length = 8) {share : Nat}
    (xu : AuthRound.ExactXU ks h share) (f g : Nat → Chunk d w) :
    N w * R d w * game ks h cfg P c T f false ≤
      N w * R d w * game ks h cfg P c T g false +
      2 * overhead d w r ks.length (quota cfg c r) := by
  have step (z : Nat → Chunk d w) (a b : Bool) :
      N w * R d w * game ks h cfg P c T z a ≤
        N w * R d w * game ks h cfg P c T z b +
        overhead d w r ks.length (quota cfg c r) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (compare ks h cfg P c T hl z a b))
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (joint_limit (wire cfg) xu (compile (steerNet P z) []) c
      Octet.up (ballot (steerNet P z))) _
  have a := step f false true
  have b := step g true false
  rw [ideal_exact] at a b
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans a (Nat.add_le_add_right b _)

/-- Independent offset at one accepted slot gives exactly the mass of a fresh
uniform block for any fixed old block and any suffix test. -/
theorem fresh_step (ack : Bytes) (x : Chunk d w) (F : Entry d w → Nat) :
    mass (words (8*d+8*w)) (fun z => F (Ledger.flip z (some (ack,x)))) =
    mass (words (8*d+8*w)) (fun y => F (some (ack,y))) := by
  simp only [Ledger.flip,Option.map_some,BitVec.xor_comm _ x]
  exact xor_mass x (fun y => F (some (ack,y)))

/-- Both endpoints see the same offset for a given send slot. The independent
offset is used immediately for feedback, before the next move is selected. -/
def online (change : Bool) :=
  mass (Ledger.draws d w r) fun xs =>
    game ks h cfg P c T (if change then Ledger.offsets xs else fun _ => 0) false

theorem wide_online (net : Net 1024 16 1 label [] r) (hl : label.length = 8)
    (test : Post.Test Bytes 1024 16) (a b : Bool) :
    let value := online (byteKeys 1104) wideHash cfg net c test
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length *
        (2 * overhead 1024 16 r (byteKeys 1104).length (quota cfg c r)) := by
  unfold online
  apply Post.sum_cost
  intro x
  exact pair_bound _ _ _ _ _ _ hl wide_xu _ _

end Retry.Renewal.Live
