import OnwardNet

set_option autoImplicit false

/-!
# Online replacement in the continued game

The reference game of `Onward` keeps every accepted block uniform and independent of the
plan's view, also when a step is a probe or a `noMask` answer. Offsets are applied to a block
before the plan's next choice, and the same offset is applied to the sender's copy.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk)
open Post (Slot Move publicTag stamp Pay localPay remotePay credited PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type}

namespace Ideal

variable (ks : List K) (h : K → Hash d w) (cfg : Config)

def testCount (P : Plan d w m r) (c : Nat) (F : Ledger.Test K d w) (k : K) (p e : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let z := transcript (h k) cfg P ⟨p,c⟩ e xs
    F z.1 k z.2

def score (P : Plan d w m r) (c : Nat) (bob extra : List Nat) (F : Ledger.Test K d w) :=
  joint2 ks bob extra (testCount h cfg P c F)

def steer : {n : Nat} → Plan d w m n → (Nat → Chunk d w) → Plan d w m n
  | _, .done, _ => .done
  | _, .send i act next, f => .send i act fun u e =>
      steer (next u (Ledger.flip (f 0) e)) (fun j => f (j+1))
  | _, .probe i t next, f => .probe i t fun e =>
      steer (next (Ledger.flip (f 0) e)) (fun j => f (j+1))

theorem shift_prepend (f : Nat → Chunk d w) (F : Ledger.Test K d w) (u : Pad w) (a : Entry d w) :
    Ledger.prepend u a (Ledger.shifted f F) =
      Ledger.shifted (fun j => f (j+1)) (Ledger.prepend u (Ledger.flip (f 0) a) F) := by
  funext hist
  rfl

variable (i c : Nat) (bob extra : List Nat)

def tail (next : Pad w → Entry d w → Plan d w m r) (F : Ledger.Test K d w) (u : Pad w)
    (a : Entry d w) (k : K) (p : Pool w) :=
  mass (stocks w extra) (fun e => testCount h cfg (next u a) (count c) (Ledger.prepend u a F) k p e)

theorem score_live (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (F : Ledger.Test K d w) (go : sendable cfg c bob extra i = true) (live : i ∈ bob) :
    score ks h cfg (.send i act next) c bob extra F =
      mass (words (8*w)) (fun u => joint ks (bob.erase i) (fun k p =>
        mass (words (Wd d w)) (fun x =>
          let out := ideal (d := d) i c p (intact (act u) u) x
          tail h cfg c extra next F u (record out.1) k out.2.masks))) := by
  have cond := of_decide_eq_true go
  obtain ⟨once,_⟩ := once_left bob extra i cond.2.2.1 live
  unfold score joint2 joint
  rw [mass_swap (words (8*w)) ks]
  apply mass_congr; intro k
  let G := fun (a : Pad w) (p : Pool w) => mass (words (Wd d w)) fun x =>
    let out := ideal (d := d) i c p (intact (act (tag (h k) a x)) (tag (h k) a x)) x
    tail h cfg c extra next F (tag (h k) a x) (record out.1) k out.2.masks
  rw [focus bob i once _ G (by
    intro p hp a ha
    have np : names p = bob := stock_names bob p hp
    unfold G tail
    rw [mass_swap]
    apply mass_congr_mem
    intro e he
    have ne : names e = extra := stock_names extra e he
    have go' : sendable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
    have hl : held ⟨p,c⟩ i = true := by simp [held,ha]
    unfold testCount
    rw [mass_tapes]
    apply mass_congr; intro x
    have st : (ideal i c (spend p i) (intact (act (tag (h k) a x)) (tag (h k) a x)) x).2 =
        ⟨(ideal i c (spend p i) (intact (act (tag (h k) a x)) (tag (h k) a x)) x).2.masks,
          count c⟩ := by
      unfold ideal; split <;> rfl
    simp only [transcript,go',hl,ite_true,ha,Option.getD_some]
    rw [st]
    rfl)]
  rw [mass_swap,mass_swap (words (8*w)) (stocks w (bob.erase i))]
  apply mass_congr; intro p
  unfold G
  rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w))]
  apply mass_congr; intro x
  exact xor_mass (h k x) (fun u =>
    let out := ideal (d := d) i c p (intact (act u) u) x
    tail h cfg c extra next F u (record out.1) k out.2.masks)

theorem score_quiet (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (F : Ledger.Test K d w) (go : sendable cfg c bob extra i = true) (gone : i ∉ bob) :
    score ks h cfg (.send i act next) c bob extra F =
      R d w * mass (words (8*w)) (fun u => joint2 ks bob (extra.erase i)
        (testCount h cfg (next u none) (count c) (Ledger.prepend u none F))) := by
  have cond := of_decide_eq_true go
  have once := once_right bob extra i cond.2.2.1 gone
  unfold score joint2 joint
  rw [mass_swap (words (8*w)) ks,← mass_scale_left]
  apply mass_congr; intro k
  rw [mass_swap (words (8*w)) (stocks w bob),← mass_scale_left]
  apply mass_congr_mem; intro p hp
  have np : names p = bob := stock_names bob p hp
  have dead : held ⟨p,c⟩ i = false := by
    simp [held,absent_mask p i (by simpa [names,np] using gone)]
  apply hide_tag (hash := h) i k extra once (fun u e => testCount h cfg (next u none) (count c)
    (Ledger.prepend u none F) k p e)
  intro e he a ha
  have ne : names e = extra := stock_names extra e he
  have go' : sendable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
  unfold testCount
  rw [mass_tapes]
  apply mass_congr; intro x
  apply mass_congr; intro xs
  simp only [transcript,go',dead,ite_true,Bool.false_eq_true,ite_false,ha,Option.getD_some,stall]
  rfl

theorem score_probe (t : Tuple d w m) (next : Entry d w → Plan d w m r) (F : Ledger.Test K d w)
    (go : probable cfg c bob extra i = true) (live : i ∈ bob) :
    score ks h cfg (.probe i t next) c bob extra F =
      R d w * joint2 ks (bob.erase i) (i::extra)
        (testCount h cfg (next none) (count c) (Ledger.prepend 0 none F)) := by
  have cond := of_decide_eq_true go
  obtain ⟨once,_⟩ := once_le bob extra i cond.2.2.1 live
  unfold score joint2 joint
  rw [← mass_scale_left]
  apply mass_congr; intro k
  rw [focus bob i once _ (fun a p => mass (stocks w extra) (fun e =>
      R d w * testCount h cfg (next none) (count c) (Ledger.prepend 0 none F) k p ((i,a)::e))) (by
    intro p hp a ha
    apply mass_congr_mem
    intro e he
    have np : names p = bob := stock_names bob p hp
    have ne : names e = extra := stock_names extra e he
    have go' : probable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
    have hl : held ⟨p,c⟩ i = true := by simp [held,ha]
    unfold testCount
    rw [mass_tapes]
    simp only [transcript,go',hl,ite_true,ha,Option.getD_some]
    rw [mass_const,WC.words_length]
    rfl)]
  rw [mass_swap,← mass_scale_left]
  apply mass_congr; intro p
  dsimp only
  rw [stock_sum,← mass_scale_left]
  apply mass_congr; intro a
  rw [mass_scale_left]

theorem score_void (t : Tuple d w m) (next : Entry d w → Plan d w m r) (F : Ledger.Test K d w)
    (go : probable cfg c bob extra i = true) (gone : i ∉ bob) :
    score ks h cfg (.probe i t next) c bob extra F =
      R d w * joint2 ks bob extra (testCount h cfg (next none) (count c) (Ledger.prepend 0 none F)) := by
  unfold score joint2 joint
  rw [← mass_scale_left]
  apply mass_congr; intro k
  rw [← mass_scale_left]
  apply mass_congr_mem; intro p hp
  rw [← mass_scale_left]
  apply mass_congr_mem; intro e he
  have np : names p = bob := stock_names bob p hp
  have ne : names e = extra := stock_names extra e he
  have go' : probable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
  have dead : held ⟨p,c⟩ i = false := by
    simp [held,absent_mask p i (by simpa [names,np] using gone)]
  unfold testCount
  rw [mass_tapes]
  simp only [transcript,go',dead,ite_true,Bool.false_eq_true,ite_false,stall]
  rw [mass_const,WC.words_length]
  rfl


theorem score_skip (P : Plan d w m (r+1)) (F G : Ledger.Test K d w)
    (stop : ∀ k p e, p ∈ stocks w bob → e ∈ stocks w extra → ∀ x xs,
      transcript (h k) cfg P ⟨p,c⟩ e (.cons x xs) = ([],p))
    (same : F [] = G []) :
    score ks h cfg P c bob extra F = R d w ^ (r+1) * joint2 ks bob extra (fun k p _ => G [] k p) := by
  unfold score joint2 joint
  rw [← mass_scale_left]
  apply mass_congr; intro k
  rw [← mass_scale_left]
  apply mass_congr_mem; intro p hp
  rw [← mass_scale_left]
  apply mass_congr_mem; intro e he
  unfold testCount
  rw [mass_tapes]
  simp only [stop k p e hp he,same,mass_const,WC.words_length,WC.tapes_length]
  unfold R
  rw [Nat.pow_succ',Nat.mul_assoc]

/-- **Exact invariance of the reference game.** Any fixed offset per slot, applied before the
plan's next choice and to the final book, leaves every joint count unchanged. -/
theorem uniform (P : Plan d w m r) (c : Nat) (bob extra : List Nat) (f : Nat → Chunk d w)
    (F : Ledger.Test K d w) :
    score ks h cfg (steer P f) c bob extra (Ledger.shifted f F) = score ks h cfg P c bob extra F := by
  induction P generalizing c bob extra f F with
  | done =>
    unfold score joint2 joint testCount
    simp only [mass_tapes_zero,steer,transcript,Ledger.shifted,Ledger.twist]
  | @send r i act next ih =>
    cases go : sendable cfg c bob extra i with
    | false =>
      have stop : ∀ (Q : Plan d w m (r+1)), (∃ act' next', Q = .send i act' next') →
          ∀ k p e, p ∈ stocks w bob → e ∈ stocks w extra → ∀ x xs,
          transcript (h k) cfg Q ⟨p,c⟩ e (.cons x xs) = ([],p) := by
        rintro Q ⟨act',next',rfl⟩ k p e hp he x xs
        have np : names p = bob := stock_names bob p hp
        have ne : names e = extra := stock_names extra e he
        have g' : sendable cfg c (names p) (names e) i = false := by
          rw [np,ne]; exact go
        simp [transcript,g']
      rw [score_skip ks h cfg c bob extra (steer (.send i act next) f) (Ledger.shifted f F) F
          (stop _ ⟨act,_,rfl⟩) rfl,
        score_skip ks h cfg c bob extra (.send i act next) F F (stop _ ⟨act,next,rfl⟩) rfl]
    | true =>
      by_cases live : i ∈ bob
      · rw [steer,score_live ks h cfg i c bob extra _ _ _ go live,
          score_live ks h cfg i c bob extra _ _ _ go live]
        apply mass_congr; intro u
        refine Eq.trans (Ledger.next_equal ks i c (bob.erase i) (intact (act u) u)
          (tail h cfg c extra (fun u a => steer (next u (Ledger.flip (f 0) a)) (fun j => f (j+1)))
            (Ledger.shifted f F) u)
          (fun a => tail h cfg c extra next F u (Ledger.flip (f 0) a)) ?_)
          (Ledger.next_flip ks i c (bob.erase i) (intact (act u) u) (f 0)
            (tail h cfg c extra next F u))
        intro a ns
        unfold tail
        rw [shift_prepend]
        exact ih u (Ledger.flip (f 0) a) (count c) ns extra _ _
      · rw [steer,score_quiet ks h cfg i c bob extra _ _ _ go live,
          score_quiet ks h cfg i c bob extra _ _ _ go live]
        congr 1
        apply mass_congr; intro u
        rw [shift_prepend]
        exact ih u (Ledger.flip (f 0) none) (count c) bob (extra.erase i) _ _
  | @probe r i t next ih =>
    cases go : probable cfg c bob extra i with
    | false =>
      have stop : ∀ (Q : Plan d w m (r+1)), (∃ next', Q = .probe i t next') →
          ∀ k p e, p ∈ stocks w bob → e ∈ stocks w extra → ∀ x xs,
          transcript (h k) cfg Q ⟨p,c⟩ e (.cons x xs) = ([],p) := by
        rintro Q ⟨next',rfl⟩ k p e hp he x xs
        have np : names p = bob := stock_names bob p hp
        have ne : names e = extra := stock_names extra e he
        have g' : probable cfg c (names p) (names e) i = false := by
          rw [np,ne]; exact go
        simp [transcript,g']
      rw [score_skip ks h cfg c bob extra (steer (.probe i t next) f) (Ledger.shifted f F) F
          (stop _ ⟨_,rfl⟩) rfl,
        score_skip ks h cfg c bob extra (.probe i t next) F F (stop _ ⟨next,rfl⟩) rfl]
    | true =>
      by_cases live : i ∈ bob
      · rw [steer,score_probe ks h cfg i c bob extra _ _ _ go live,
          score_probe ks h cfg i c bob extra _ _ _ go live]
        congr 1
        rw [shift_prepend]
        exact ih (Ledger.flip (f 0) none) (count c) _ _ _ _
      · rw [steer,score_void ks h cfg i c bob extra _ _ _ go live,
          score_void ks h cfg i c bob extra _ _ _ go live]
        congr 1
        rw [shift_prepend]
        exact ih (Ledger.flip (f 0) none) (count c) _ _ _ _

end Ideal

variable {label : Bytes} {start : Cache d w}

def steerNet : {b : Cache d w} → {n : Nat} → Net d w m label b n → (Nat → Chunk d w) →
    Net d w m label b n
  | _, _, .done, _ => .done
  | _, _, .step j a next, f => .step j a fun u e =>
      steerNet (next u (Ledger.flip (f 0) e)) (fun i => f (i+1))

theorem compiled (P : Net d w m label start r) (prev : List (Slot w)) (f : Nat → Chunk d w) :
    compile (steerNet P f) prev = Ideal.steer (compile P prev) f := by
  induction P generalizing prev f with
  | done => rfl
  | step j a next ih =>
    cases own : a.own with
    | true => simp only [steerNet,compile,own,ite_true,Ideal.steer,Ledger.reply_flip,ih]
    | false => simp only [steerNet,compile,own,Bool.false_eq_true,ite_false,Ideal.steer,
        Ledger.reply_flip,ih]

theorem trace_shift (P : Net d w m label start r) (book : Book d w) (f : Nat → Chunk d w) :
    logOf (steerNet P f) book = logOf P (Ledger.twist f book) := by
  induction P generalizing book f with
  | done => rfl
  | step j a next ih =>
    cases book with
    | nil => rfl
    | cons q ys =>
      obtain ⟨u,e⟩ := q
      cases own : a.own with
      | true => simp only [steerNet,logOf,own,ite_true,Ledger.twist,Ledger.reply_flip,ih]
      | false => simp only [steerNet,logOf,own,Bool.false_eq_true,ite_false,Ledger.twist,
          Ledger.reply_flip,ih]

theorem exhibit_build (P : Net d w m label start r) (book : Book d w) (p : Pool w)
    (f : Nat → Chunk d w) :
    Live.exhibit f (build (steerNet P f) book p) = build P (Ledger.twist f book) p := by
  simp only [build,Live.exhibit,Live.shade_pay,ballot,trace_shift]

variable (ks : List K) (h : K → Hash d w) (cfg : Config)
    (P : Net d w m label [] r) (c : Nat) (T : Post.Test K d w)

/-- Offsets `f` per slot. The plan reacts to shifted blocks and the test sees shifted copies. -/
def game (f : Nat → Chunk d w) (spec : Bool) :=
  joint2 ks Octet.up [] fun k p _ => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    let Q := steerNet P f
    let v := if spec then reference (h k) cfg Q ⟨p,c⟩ xs else real (h k) cfg Q ⟨p,c⟩ xs
    flag (T (Live.exhibit f v) k)

theorem ideal_exact (f : Nat → Chunk d w) :
    game ks h cfg P c T f true =
      Ideal.score ks h cfg (compile P []) c Octet.up [] (fun book k p => flag (T (build P book p) k)) := by
  rw [← Ideal.uniform ks h cfg _ c Octet.up [] f,← compiled]
  unfold game Ideal.score joint2 joint Ideal.testCount
  apply mass_congr; intro k
  apply mass_congr; intro p
  apply mass_congr_mem; intro e he
  have ee : e = [] := by simpa [stocks] using he
  subst ee
  apply mass_congr; intro xs
  simp only [ite_true,reference,exhibit_build,Ledger.shifted]

theorem compare (strict : cfg.strict = true) (hl : label.length = 8) (f : Nat → Chunk d w)
    (a b : Bool) :
    game ks h cfg P c T f a ≤ game ks h cfg P c T f b +
      tally h cfg ks (compile (steerNet P f) []) c Octet.up [] (ballot (steerNet P f)) := by
  unfold game tally joint2 joint
  rw [← mass_add]
  apply mass_mono; intro k
  rw [← mass_add]
  apply Ticket.mass_mono_mem; intro p hp
  have front : Frontier (names p) := by
    rw [show names p = Octet.up from stock_names _ _ hp]
    exact Returns.roots
  rw [← mass_add]
  apply Ticket.mass_mono_mem; intro e he
  have ee : e = [] := by simpa [stocks] using he
  subst ee
  rw [← mass_add]
  apply mass_mono; intro xs
  cases f' : fault (h k) cfg (compile (steerNet P f) []) ⟨p,c⟩ [] xs (ballot (steerNet P f)) with
  | false =>
    dsimp only
    rw [coupled (h k) cfg strict hl (steerNet P f) ⟨p,c⟩ xs front f',ite_self,ite_self]
    exact Nat.le_add_right _ _
  | true =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact (show ∀ q, flag q ≤ flag true by intro q; cases q <;> decide) _

def overhead2 (d w r len q : Nat) :=
  (2 * q * R d w + q * N w) * total2 (d := d) (w := w) (List.replicate len ()) Octet.up [] r

theorem pair_bound (strict : cfg.strict = true) (hl : label.length = 8) {share : Nat}
    (xu : AuthRound.ExactXU ks h share) (f g : Nat → Chunk d w) :
    N w * R d w * game ks h cfg P c T f false ≤
      N w * R d w * game ks h cfg P c T g false +
      2 * ((2 * Post.budget (wire cfg) c r * R d w + Post.budget (wire cfg) c r * N w) *
        total2 (d := d) (w := w) ks Octet.up [] r) := by
  have step (z : Nat → Chunk d w) (a b : Bool) :
      N w * R d w * game ks h cfg P c T z a ≤
        N w * R d w * game ks h cfg P c T z b +
        (2 * Post.budget (wire cfg) c r * R d w + Post.budget (wire cfg) c r * N w) *
          total2 (d := d) (w := w) ks Octet.up [] r := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (compare ks h cfg P c T strict hl z a b))
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (onward_limit cfg xu strict (compile (steerNet P z) []) c
      Octet.up [] (ballot (steerNet P z))) _
  have a := step f false true
  have b := step g true false
  rw [ideal_exact] at a b
  rw [Nat.two_mul,← Nat.add_assoc]
  exact Nat.le_trans a (Nat.add_le_add_right b _)

/-- Real blocks against blocks shifted by an independent uniform tape, one offset per slot,
shown to the plan before its next choice and to the final test. -/
def online (change : Bool) :=
  mass (Ledger.draws d w r) fun xs =>
    game ks h cfg P c T (if change then Ledger.offsets xs else fun _ => 0) false

/-- **Profile 6 online replacement, continued after `noMask`.** At most `2(2q/2^128 + q/2^8704)`
in either direction. -/
theorem wide_online (net : Net 1024 16 m label [] r) (cfg : Config) (strict : cfg.strict = true)
    (hl : label.length = 8) (test : Post.Test Bytes 1024 16) (c : Nat) (a b : Bool) :
    let value := online (byteKeys 1104) Post.wideHash cfg net c test
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (Ledger.draws 1024 16 r).length *
        (2 * ((2 * Post.budget (wire cfg) c r * R 1024 16 + Post.budget (wire cfg) c r * N 16) *
          total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r)) := by
  unfold online
  apply Post.sum_cost
  intro x
  exact pair_bound _ _ _ net c test strict hl Post.wide_xu _ _

theorem flip_zero (e : Entry d w) : Ledger.flip 0 e = e := by
  cases e with
  | none => rfl
  | some q =>
    obtain ⟨a,z⟩ := q
    show some (a,0 ^^^ z) = some (a,z)
    simp

theorem steer_zero (Q : Net d w m label start r) : steerNet Q (fun _ => 0) = Q := by
  induction Q with
  | done => rfl
  | step j a next ih =>
    show Net.step j a (fun u e => steerNet (next u (Ledger.flip 0 e)) (fun _ => 0)) = Net.step j a next
    congr 1
    funext u e
    rw [flip_zero]
    exact ih u e

theorem twist_zero (book : Book d w) : Ledger.twist (fun _ => 0) book = book := by
  induction book with
  | nil => rfl
  | cons q ys ih =>
    obtain ⟨u,e⟩ := q
    show (u,Ledger.flip 0 e) :: Ledger.twist (fun _ => 0) ys = (u,e) :: ys
    rw [flip_zero,ih]

theorem shade_zero (pay : Pay d w) : Live.shade (fun _ => 0) pay = pay := by
  induction pay with
  | nil => rfl
  | cons q ys ih =>
    cases q with
    | none =>
      show none :: Live.shade (fun _ => 0) ys = none :: ys
      rw [ih]
    | some z =>
      show some (0 ^^^ z) :: Live.shade (fun _ => 0) ys = some z :: ys
      rw [ih]; simp

theorem exhibit_zero (v : PairView d w) : Live.exhibit (fun _ => 0) v = v := by
  obtain ⟨a,b,c⟩ := v
  show (Ledger.twist (fun _ => 0) a,Live.shade (fun _ => 0) b,c) = (a,b,c)
  rw [twist_zero,shade_zero]

/-- The zero tape gives the original adaptive experiment: the same plan and the same view. -/
theorem zero_tape (spec : Bool) :
    game ks h cfg P c T (fun _ => 0) spec =
      joint2 ks Octet.up [] fun k p _ => mass (WC.tapes (words (Wd d w)) r) fun xs =>
        flag (T (if spec then reference (h k) cfg P ⟨p,c⟩ xs else real (h k) cfg P ⟨p,c⟩ xs) k) := by
  unfold game
  simp only [steer_zero,exhibit_zero]

end Retry.Renewal.Onward
