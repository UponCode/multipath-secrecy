import TransitFlow

set_option autoImplicit false

namespace Retry.Renewal.Ledger
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}


variable {r : Nat}

/-- A terminal observer can see all accepted key chunks. No chunk
is available to the strategy while it is running. -/
abbrev Chunk (d w : Nat) := BitVec (8*d+8*w)
abbrev Entry (d w : Nat) := Option (Bytes × Chunk d w)
abbrev Book (d w : Nat) := List (Pad w × Entry d w)
def record : Decision d w → Entry d w
  | .accepted mat ack => some (ack,mat.chunk)
  | _ => none

def reply (e : Entry d w) := e.map Prod.fst

theorem redact (dec : Decision d w) : reply (record dec) = observeStep dec := by
  cases dec <;> rfl

def transcript (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → Book d w × Pool w
  | _, .done _, s, .nil => ([],s.masks)
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let out := ideal i s.checks (spend s.masks i) (intact A u) x
      let ack := record out.1
      let z := transcript H cfg (next u (reply ack)) out.2 xs
      ((u,ack)::z.1,z.2)
    else ([],s.masks)

abbrev Test (K : Type) (d w : Nat) := Book d w → K → Pool w → Nat

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

def testCount (P : Tree d w m r) (c : Nat) (F : Test K d w)
    (k : K) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let z := transcript (h k) cfg P ⟨p,c⟩ xs
    F z.1 k z.2

def score (P : Tree d w m r) (c : Nat) (ns : List Nat) (F : Test K d w) :=
  joint ks ns (testCount h cfg P c F)

def Balanced (F G : Test K d w) := ∀ hist ns, joint ks ns (F hist) = joint ks ns (G hist)

def prepend (u : Pad w) (ack : Entry d w) (F : Test K d w) : Test K d w :=
  fun hist => F ((u,ack)::hist)

theorem carried {F G : Test K d w} (e : Balanced (d := d) ks F G) (u : Pad w) (ack : Entry d w) :
    Balanced (d := d) ks (prepend u ack F) (prepend u ack G) :=
  fun hist => e ((u,ack)::hist)

theorem renewal_identity (ks : List K) (ns : List Nat) (i c : Nat)
    (T : Entry d w → K → Pool w → Nat) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p true x
        T (record out.1) k out.2.masks))) =
    mass (words ((8*d+8*w)+8*w)) (fun o =>
      joint ks (2*i::(2*i+1)::ns) (T (some (ackOf i o, Data.chunkOf o)))) := by
  simp only [joint_new]
  rw [mass_swap _ ks]
  apply mass_congr
  intro k
  rw [mass_swap _ (stocks w ns)]
  apply mass_congr
  intro p
  rw [split_raw]
  apply mass_congr
  intro o
  apply mass_congr
  intro a
  apply mass_congr
  intro b
  simp [ideal,legitimate,fields,record,ackOf]

theorem next_equal (i c : Nat) (ns : List Nat) (pass : Bool)
    (F G : Entry d w → K → Pool w → Nat)
    (eq : ∀ a names, joint ks names (F a) = joint ks names (G a)) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        F (record out.1) k out.2.masks))) =
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        G (record out.1) k out.2.masks))) := by
  cases pass with
  | false =>
    simp only [ideal,Bool.false_eq_true,ite_false,record,mass_const,mass_scale_left]
    exact congrArg ((words (Wd d w)).length * ·) (eq none ns)
  | true =>
    rw [renewal_identity,renewal_identity]
    exact mass_congr _ fun _ => eq _ _

def valueOf (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (F : Test K d w)
    (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let a := record out.1
  testCount h cfg (next u (reply a)) (count c) (prepend u a F) k out.2.masks

theorem regroup (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
    (go : valid cfg c ns i = true) (F : Test K d w) :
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
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
    (stop : valid cfg c ns i = false) (F : Test K d w) :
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

theorem balanced_score (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (F G : Test K d w) (eq : Balanced (d := d) ks F G) :
    score ks h cfg P c ns F = score ks h cfg P c ns G := by
  induction P generalizing c ns F G with
  | done g =>
    unfold score testCount
    simp only [mass_tapes_zero,transcript]
    exact eq [] ns
  | step i act next ih =>
    cases go : valid cfg c ns i with
    | false => rw [skip_score _ _ _ _ _ _ _ _ go,skip_score _ _ _ _ _ _ _ _ go,eq]
    | true =>
      rw [regroup _ _ _ _ _ _ _ _ go,regroup _ _ _ _ _ _ _ _ go]
      apply mass_congr
      intro u
      let T := fun (W : Test K d w) a => testCount h cfg (next u (reply a))
        (count c) (prepend u a W)
      exact next_equal (d := d) ks i c (ns.erase i) (intact (act u) u) (T F) (T G)
        (fun a names => ih u (reply a) (count c) names _ _ (carried ks eq u a))

theorem score_scale (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (F : Test K d w) (a : Nat) :
    score ks h cfg P c ns (fun hist k p => a * F hist k p) =
      a * score ks h cfg P c ns F := by
  unfold score joint testCount
  simp only [mass_scale_left]

def observeOnly (target : List Nat) (obs : Book d w → Nat) : Test K d w :=
  fun hist _ p => if p.map Prod.fst = target then obs hist else 0

def bothTests (target : List Nat) (obs : Book d w → Nat) (secret : K → Pool w → Nat) :
    Test K d w := fun hist k p =>
      observeOnly target obs hist k p * secret k p

theorem fiber (ns target : List Nat) (obs : Book d w → Nat) (F : K → Pool w → Nat)
    (hist : Book d w) :
    joint ks ns (bothTests target obs F hist) =
      (if ns = target then obs hist else 0) * joint ks ns F := by
  unfold joint
  rw [← mass_scale_left]
  apply mass_congr
  intro k
  rw [← mass_scale_left]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [bothTests,observeOnly,stock_names ns p hp]

/-- Exact factorization before any conditioning or division. On the
ideal side every fixed terminal list has uniform independent masks and
the original key law, even after selecting transcripts. -/
theorem ideal_fresh (P : Tree d w m r) (c : Nat) (ns target : List Nat)
    (obs : Book d w → Nat) (F : K → Pool w → Nat) :
    (ks.length * size w target) *
      score ks h cfg P c ns (bothTests target obs F) =
    joint ks target F *
      score ks h cfg P c ns (observeOnly target obs) := by
  rw [← score_scale,← score_scale]
  apply balanced_score
  intro hist names
  have e : observeOnly target obs hist (K := K) =
      bothTests target obs (fun _ _ => 1) hist := by
    funext k p; simp [bothTests]
  unfold joint
  simp only [mass_scale_left]
  change _ * joint ks names (bothTests target obs F hist) =
    joint ks target F * joint ks names (observeOnly target obs hist)
  rw [e,fiber,fiber]
  by_cases yes : names = target
  · subst names
    have eq : joint ks target (fun _ (_ : Pool w) => 1) = ks.length * size w target := by
      simp [joint,mass_const,size]
    rw [eq]; ac_rfl
  · simp [yes]

def flip (z : Chunk d w) (a : Entry d w) : Entry d w :=
  a.map (fun p => (p.1,z ^^^ p.2))

theorem reply_flip (z : Chunk d w) (a : Entry d w) : reply (flip z a) = reply a := by
  cases a <;> rfl

def twist (f : Nat → Chunk d w) : Book d w → Book d w
  | [] => []
  | (u,a)::tail => (u,flip (f 0) a)::twist (fun j => f (j+1)) tail

def shifted (f : Nat → Chunk d w) (F : Test K d w) : Test K d w :=
  fun hist => F (twist f hist)

theorem next_flip (i c : Nat) (ns : List Nat) (pass : Bool) (z : Chunk d w)
    (T : Entry d w → K → Pool w → Nat) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        T (flip z (record out.1)) k out.2.masks))) =
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        T (record out.1) k out.2.masks))) := by
  cases pass with
  | false => rfl
  | true =>
    rw [renewal_identity ks ns i c (fun a => T (flip z a)),renewal_identity]
    rw [KeyGrowth.mass_split (g := 8*d+8*w) (w := 8*w),
      KeyGrowth.mass_split (g := 8*d+8*w) (w := 8*w)]
    simp only [ackOf,Data.chunkOf,Data.confOf,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey,
      flip,Option.map_some]
    rw [mass_swap,mass_swap (words (8*d+8*w))]
    apply mass_congr
    intro q
    exact xor_mass z (fun chunk =>
      joint ks (2*i::(2*i+1)::ns) (T (some (bigBytes 4 i ++ toBytes w q,chunk))))

/-- Every step can independently XOR its accepted chunk by any fixed
offset without changing the ideal joint distribution. This includes
tests of the ACKs, secret hash key and final masks. -/
theorem chunks_uniform (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (f : Nat → Chunk d w) (F : Test K d w) :
    score ks h cfg P c ns (shifted f F) = score ks h cfg P c ns F := by
  induction P generalizing c ns f F with
  | done g =>
    unfold score testCount
    simp only [mass_tapes_zero,transcript,shifted,twist]
  | step i act next ih =>
    cases go : valid cfg c ns i with
    | false =>
      rw [skip_score _ _ _ _ _ _ _ _ go,skip_score _ _ _ _ _ _ _ _ go]
      rfl
    | true =>
      rw [regroup _ _ _ _ _ _ _ _ go,regroup _ _ _ _ _ _ _ _ go]
      apply mass_congr
      intro u
      let T := fun (W : Test K d w) a => testCount h cfg (next u (reply a))
        (count c) (prepend u a W)
      refine Eq.trans (next_equal ks i c (ns.erase i) (intact (act u) u)
          (T (shifted f F)) (fun a => T F (flip (f 0) a)) ?_)
        (next_flip ks i c (ns.erase i) (intact (act u) u) (f 0) (T F))
      intro a names
      unfold T
      rw [reply_flip]
      exact ih u (reply a) (count c) names (fun j => f (j+1)) (prepend u (flip (f 0) a) F)

end Retry.Renewal.Ledger
