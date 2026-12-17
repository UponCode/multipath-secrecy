import RenewWire

set_option autoImplicit false

/-!
# Joint distribution of a redacted execution and its residual secrets

The observer gets the masked tag and the response or refusal on each
processed step. The next name is chosen by the known strategy. At the
end a mathematical test may also inspect the retained secret hash key
and the entire reserve. The terminal test is not fed back to the strategy.
The ideal law is exactly uniform in the key and all live masks, given
the observed history and final ordered list of names. The real law is
close as a joint distribution. No pointwise posterior bound is inferred.
-/

namespace Retry.Renewal
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

variable {r : Nat}

abbrev History (w : Nat) := List (Pad w × Option Bytes)

def transcript (spec : Bool) (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → History w × Pool w
  | _, .done _, s, .nil => ([],s.masks)
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let out := if spec then ideal i s.checks (spend s.masks i) (intact A u) x
        else execute H cfg s i (A.body x)
      let ack := observeStep out.1
      let z := transcript spec H cfg (next u ack) out.2 xs
      ((u,ack)::z.1,z.2)
    else ([],s.masks)

theorem no_difference (H : Hash d w) (cfg : Rules) (P : Tree d w m r)
    (s : State w) (xs : Tape (Raw d w) r) (ok : fails H cfg false P s xs = false) :
    transcript false H cfg P s xs = transcript true H cfg P s xs := by
  induction P generalizing s with
  | done g => cases xs; rfl
  | step i act next ih =>
    cases xs with
    | cons x xs =>
      cases e : valid cfg s.checks (s.masks.map Prod.fst) i with
      | false => simp only [transcript,e,Bool.false_eq_true,ite_false]
      | true =>
        simp only [fails,e,ite_true] at ok
        split at ok
        next same =>
          have eq := (snapshot_exact _ _).mp same
          simp only [transcript,e,ite_true,Bool.false_eq_true,ite_false,← eq]
          rw [ih _ _ _ xs ok]
        next => contradiction

abbrev Test (K : Type) (w : Nat) := History w → K → Pool w → Nat

variable (ks : List K) (h : K → Hash d w) (cfg : Rules)

def testCount (spec : Bool) (P : Tree d w m r) (c : Nat) (F : Test K w)
    (k : K) (p : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let z := transcript spec (h k) cfg P ⟨p,c⟩ xs
    F z.1 k z.2

def score (spec : Bool) (P : Tree d w m r) (c : Nat) (ns : List Nat) (F : Test K w) :=
  joint ks ns (testCount h cfg spec P c F)

def Balanced (F G : Test K w) := ∀ hist ns, joint ks ns (F hist) = joint ks ns (G hist)

def prepend (u : Pad w) (ack : Option Bytes) (F : Test K w) : Test K w :=
  fun hist => F ((u,ack)::hist)

theorem carried {F G : Test K w} (e : Balanced ks F G) (u : Pad w) (ack : Option Bytes) :
    Balanced ks (prepend u ack F) (prepend u ack G) :=
  fun hist => e ((u,ack)::hist)

theorem next_equal (i c : Nat) (ns : List Nat) (pass : Bool)
    (F G : Option Bytes → K → Pool w → Nat)
    (eq : ∀ a names, joint ks names (F a) = joint ks names (G a)) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        F (observeStep out.1) k out.2.masks))) =
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        G (observeStep out.1) k out.2.masks))) := by
  cases pass with
  | false =>
    simp only [ideal,Bool.false_eq_true,ite_false,observeStep,mass_const,mass_scale_left]
    exact congrArg ((words (Wd d w)).length * ·) (eq none ns)
  | true =>
    rw [renewal_identity,renewal_identity]
    exact mass_congr _ fun _ => eq _ _

def valueOf (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (F : Test K w)
    (u : Pad w) (k : K) (p : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let a := observeStep out.1
  testCount h cfg true (next u a) (count c) (prepend u a F) k out.2.masks

theorem regroup (i c : Nat) (act : Pad w → Action d w m)
    (next : Pad w → Option Bytes → Tree d w m r) (ns : List Nat)
    (go : valid cfg c ns i = true) (F : Test K w) :
    score ks h cfg true (.step i act next) c ns F =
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
    (stop : valid cfg c ns i = false) (F : Test K w) :
    score ks h cfg true (.step i act next) c ns F =
      R d w ^ (r+1) * joint ks ns (F []) := by
  unfold score joint
  rw [← mass_scale_left]
  apply mass_congr
  intro k
  rw [← mass_scale_left]
  unfold mass
  rw [List.map_congr_left (g := fun p => R d w ^ (r+1) * F [] k p) (by
    intro p hp
    change testCount h cfg true (.step i act next) c F k p = _
    simp only [testCount,mass_tapes,transcript,stock_names ns p hp,stop,
      Bool.false_eq_true,ite_false,mass_const,WC.words_length,WC.tapes_length]
    unfold R
    rw [Nat.pow_succ',Nat.mul_assoc])]

theorem balanced_score (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (F G : Test K w) (eq : Balanced ks F G) :
    score ks h cfg true P c ns F = score ks h cfg true P c ns G := by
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
      let T := fun (W : Test K w) a => testCount h cfg true (next u a)
        (count c) (prepend u a W)
      exact next_equal (d := d) ks i c (ns.erase i) (intact (act u) u) (T F) (T G)
        (fun a names => ih u a (count c) names _ _ (carried ks eq u a))

theorem score_scale (spec : Bool) (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (F : Test K w) (a : Nat) :
    score ks h cfg spec P c ns (fun hist k p => a * F hist k p) =
      a * score ks h cfg spec P c ns F := by
  unfold score joint testCount
  simp only [mass_scale_left]

def observeOnly (target : List Nat) (obs : History w → Nat) : Test K w :=
  fun hist _ p => if p.map Prod.fst = target then obs hist else 0

def bothTests (target : List Nat) (obs : History w → Nat) (secret : K → Pool w → Nat) :
    Test K w := fun hist k p =>
      observeOnly target obs hist k p * secret k p

theorem fiber (ns target : List Nat) (obs : History w → Nat) (F : K → Pool w → Nat)
    (hist : History w) :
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
    (obs : History w → Nat) (F : K → Pool w → Nat) :
    (ks.length * size w target) *
      score ks h cfg true P c ns (bothTests target obs F) =
    joint ks target F *
      score ks h cfg true P c ns (observeOnly target obs) := by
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

def indicator (T : History w → K → Pool w → Bool) : Test K w :=
  fun hist k p => flag (T hist k p)

theorem compare_scores (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (T : History w → K → Pool w → Bool) (a b : Bool) :
    score ks h cfg a P c ns (indicator T) ≤ score ks h cfg b P c ns (indicator T) +
      bad ks h cfg false P c ns := by
  unfold score bad joint testCount losses
  rw [← mass_add]
  apply mass_mono
  intro k
  rw [← mass_add]
  apply mass_mono
  intro p
  rw [← mass_add]
  apply mass_mono
  intro xs
  cases ok : fails (h k) cfg false P ⟨p,c⟩ xs with
  | false =>
    have eq : transcript a (h k) cfg P ⟨p,c⟩ xs = transcript b (h k) cfg P ⟨p,c⟩ xs := by
      cases a <;> cases b <;> first | rfl | exact no_difference _ _ _ _ _ ok |
        exact (no_difference _ _ _ _ _ ok).symm
    rw [eq]
    exact Nat.le_add_right _ _
  | true =>
    simp only [indicator,flag,ite_true]
    split <;> omega

/-- Either direction. The terminal predicate may inspect both the entire
secret reserve and hash key, not only the values of a chosen pair. -/
theorem pilot3_distance (P : Tree 1024 8 2 r) (c : Nat)
    (T : History 8 → Bytes → Pool 8 → Bool) (a b : Bool) :
    let value := fun spec =>
      score (byteKeys 1064) pilot3Hash cfg spec P c Octet.up (indicator T)
    2^64 * 2^8448 * value a ≤ 2^64 * 2^8448 * value b +
      (r * 2^8448 + r * 2^64) * total 1024 8 r (byteKeys 1064).length Octet.up := by
  have h0 := rate pilot3_xu cfg false c P Octet.up
  unfold N R at h0
  simp only [show Wd 1024 8 = 8448 by decide,show 8*8 = 64 by decide,extra,
    Bool.false_eq_true,ite_false,Nat.add_zero] at h0
  have scale {x y z n e : Nat} (hxy : x ≤ y + z) (he : n * z ≤ e) : n*x ≤ n*y+e := by
    have step := Nat.mul_le_mul_left n hxy
    rw [Nat.mul_add] at step
    exact Nat.le_trans step (Nat.add_le_add_left he _)
  have step := scale (n := 2^64 * 2^8448)
    (compare_scores (byteKeys 1064) pilot3Hash cfg P c Octet.up T a b) h0
  dsimp only
  exact step

theorem pilot3_fresh (P : Tree 1024 8 2 r) (c : Nat) (target : List Nat)
    (obs : History 8 → Nat) (F : Bytes → Pool 8 → Nat) :
    ((byteKeys 1064).length * size 8 target) *
      score (byteKeys 1064) pilot3Hash cfg true P c Octet.up (bothTests target obs F) =
    joint (byteKeys 1064) target F *
      score (byteKeys 1064) pilot3Hash cfg true P c Octet.up (observeOnly target obs) :=
  ideal_fresh _ _ _ _ _ _ _ _ _

/-- History and residual masks from actual byte windows, without stopping
at the first divergence from the ideal. -/
def byteTranscript (H : Hash d w) (conf : Config) (label : Bytes) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → History w × Pool w
  | _, .done _, s, .nil => ([],s.masks)
  | _, .step i act next, s, .cons x xs =>
    if valid (wire conf) s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let out := bytesStep H conf label s i ((act u).body x)
      let ack := observeStep out.1
      let z := byteTranscript H conf label (next u ack) out.2 xs
      ((u,ack)::z.1,z.2)
    else ([],s.masks)

theorem bytes_history (H : Hash d w) (conf : Config) (label : Bytes)
    (P : Tree d w m r) (s : State w) (xs : Tape (Raw d w) r)
    (hl : label.length = 8) (routes : m+1 ≤ 256) :
    byteTranscript H conf label P s xs = transcript false H (wire conf) P s xs := by
  induction P generalizing s with
  | done g => cases xs; rfl
  | step i act next ih =>
    cases xs with
    | cons x xs =>
      by_cases go : valid (wire conf) s.checks (s.masks.map Prod.fst) i = true
      · have cond := of_decide_eq_true go
        have hi : i < 2^31 := cond.2.1.resolve_right (by simp [wire])
        have eq := fun t : Tuple d w m => bytes_exact H conf label s i t hl cond.1 hi routes
        simp only [byteTranscript,transcript,eq,execute,hi,ite_true,wire,ih,
          Bool.false_eq_true,ite_false]
      · simp only [byteTranscript,transcript,ite_eq_right go]

section Examples

def tiny (i : Nat) (n : Nat) (f : Pad 1 → Action 1 1 1) : Tree 1 1 1 2 :=
  .step i f (fun _ _ => .step n (fun u => passAll u (.cons 7 .nil) (.cons 4 .nil))
    (fun _ _ => .done (some (33,22))))

def sendOne (u : Pad 1) : Action 1 1 1 := passAll u (.cons 5 .nil) (.cons 11 .nil)
def tinyHash : Hash 1 1 := fun _ => 0
def testStock : State 1 := ⟨numbered 8 (List.replicate 8 0),0⟩
def testLabel : Bytes := List.replicate 8 0
def testDraw : Tape (Raw 1 1) 2 :=
  .cons (assemble 23 17 18) (.cons (assemble 42 21 22) .nil)

theorem two_updates :
    let P := tiny 8 16 sendOne
    let z := byteTranscript tinyHash ⟨none,true⟩ testLabel P testStock testDraw
    z.1.length = 2 ∧ z.2.length = 10 ∧ maskOf z.2 8 = none ∧
    maskOf z.2 16 = none ∧ maskOf z.2 17 = some 18 ∧
    maskOf z.2 32 = some 21 ∧ maskOf z.2 33 = some 22 ∧
    wireFails tinyHash ⟨none,true⟩ testLabel false P testStock testDraw = false ∧
    wireFails tinyHash ⟨none,true⟩ testLabel true P testStock testDraw = true := by decide

def rejectOne (u : Pad 1) : Action 1 1 1 :=
  channels u (.cons 5 .nil) (.cons 11 .nil) (.cons (.shift 0) .nil) (.shift 0)
    (.cons (.shift 1) (.cons (.shift 0) .nil))

theorem refused_spent :
    let P := tiny 8 9 rejectOne
    let z := byteTranscript tinyHash ⟨none,false⟩ testLabel P testStock testDraw
    z.1.head? = some (0,none) ∧ z.2.length = 8 ∧ maskOf z.2 8 = none ∧
    maskOf z.2 16 = none ∧ maskOf z.2 17 = none ∧ maskOf z.2 18 = some 21 ∧
    wireFails tinyHash ⟨none,false⟩ testLabel false P testStock testDraw = false := by decide

/-- The event detects even a changed word accepted by a degenerate
test hash. The numerical theorem does not apply to that hash. -/
def moveOne (u : Pad 1) : Action 1 1 1 :=
  channels u (.cons 5 .nil) (.cons 11 .nil) (.cons (.shift 1) .nil) (.shift 0)
    (.cons (.shift 0) (.cons (.shift 0) .nil))

theorem changed_detected :
    wireFails tinyHash ⟨none,true⟩ testLabel false (tiny 8 16 moveOne)
      testStock testDraw = true := by decide

end Examples

end Retry.Renewal
