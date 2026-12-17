import OnwardWire

set_option autoImplicit false

/-!
# Explicit online replacement

Each slot has a uniform independent draw. It replaces the accepted block before
the continuation runs and replaces every present copy shown to the final test.
Equality with uniform shifts is exact for the reference experiment. Coupling
bounds the two real experiments without assuming equality on faulty copies.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Direct

/-- One draw replaces the payload if present. Refusals have no payload. -/
def put (x : Chunk d w) (e : Entry d w) : Entry d w := e.map fun p => (p.1,x)

def paint (f : Nat → Chunk d w) : Book d w → Book d w
  | [] => []
  | (u,e)::ys => (u,put (f 0) e)::paint (fun j => f (j+1)) ys

def credit (f : Nat → Chunk d w) : Pay d w → Pay d w
  | [] => []
  | a::ys => (a.map fun _ => f 0)::credit (fun j => f (j+1)) ys

def showView (f : Nat → Chunk d w) (v : PairView d w) : PairView d w :=
  (paint f v.1, credit f v.2.1, v.2.2)

/-- The next decision receives the new block immediately. -/
def adapt : {b : Cache d w} → {n : Nat} → Net d w m label b n → (Nat → Chunk d w) →
    Net d w m label b n
  | _, _, .done, _ => .done
  | _, _, .step j a next, f => .step j a fun u e =>
      adapt (next u (put (f 0) e)) (fun i => f (i+1))

def plan : {n : Nat} → Plan d w m n → (Nat → Chunk d w) → Plan d w m n
  | _, .done, _ => .done
  | _, .send i a next, f => .send i a fun u e =>
      plan (next u (put (f 0) e)) (fun j => f (j+1))
  | _, .probe i t next, f => .probe i t fun e =>
      plan (next (put (f 0) e)) (fun j => f (j+1))

theorem reply_put (x : Chunk d w) (e : Entry d w) : reply (put x e) = reply e := by
  cases e <;> rfl

theorem adapt_compile (P : Net d w m label start r) (prev : List (Slot w)) (f : Nat → Chunk d w) :
    compile (adapt P f) prev = plan (compile P prev) f := by
  induction P generalizing prev f with
  | done => rfl
  | step j a next ih =>
    cases own : a.own <;>
      simp only [adapt,compile,own,ite_true,Bool.false_eq_true,ite_false,plan,reply_put,ih]

theorem adapt_log (P : Net d w m label start r) (book : Book d w) (f : Nat → Chunk d w) :
    logOf (adapt P f) book = logOf P (paint f book) := by
  induction P generalizing book f with
  | done => rfl
  | step j a next ih =>
    cases book with
    | nil => rfl
    | cons q ys =>
      obtain ⟨u,e⟩ := q
      cases own : a.own <;>
        simp only [adapt,logOf,own,ite_true,Bool.false_eq_true,ite_false,paint,reply_put,ih]

theorem credit_pay (book : Book d w) (v : Post.Ballot w) (f : Nat → Chunk d w) :
    credit f (remotePay book v) = remotePay (paint f book) v := by
  induction book generalizing v f with
  | nil => rfl
  | cons q ys ih =>
    obtain ⟨u,e⟩ := q
    cases e with
    | none => simp [remotePay,credit,Post.credited,paint,put,ih]
    | some z =>
      obtain ⟨a,b⟩ := z
      simp [remotePay,credit,paint,put,Post.credited,ih]

theorem show_build (P : Net d w m label start r) (book : Book d w) (p : Pool w)
    (f : Nat → Chunk d w) :
    showView f (build (adapt P f) book p) = build P (paint f book) p := by
  simp only [build,showView,credit_pay,ballot,adapt_log]

abbrev Score (d w : Nat) := Book d w → Pool w → Nat

def trial (H : Hash d w) (cfg : Config) (P : Plan d w m r) (s : State w) (e : Pool w)
    (xs : Tape (Raw d w) r) (F : Score d w) (direct : Bool) :=
  mass (draws d w r) fun ys =>
    let f := offsets ys
    let Q := if direct then plan P f else Ideal.steer P f
    let out := transcript H cfg Q s e xs
    F (if direct then paint f out.1 else Ledger.twist f out.1) out.2

theorem head_mass (e : Entry d w) (F : Entry d w → Nat) :
    mass (words (8*d+8*w)) (fun y => F (put y e)) =
    mass (words (8*d+8*w)) (fun y => F (Ledger.flip y e)) := by
  cases e with
  | none => rfl
  | some z => exact (Live.fresh_step z.1 z.2 F).symm

variable (H : Hash d w) (cfg : Config)
def more (F : Score d w) (u : Pad w) (a : Entry d w) : Score d w :=
  fun book p => F ((u,a)::book) p

theorem advance (next : Entry d w → Plan d w m r) (s : State w) (e : Pool w)
    (xs : Tape (Raw d w) r) (F : Score d w) (u : Pad w) (a : Entry d w)
    (ih : ∀ b G, trial H cfg (next b) s e xs G true = trial H cfg (next b) s e xs G false) :
    mass (words (8*d+8*w)) (fun y =>
      trial H cfg (next (put y a)) s e xs (more F u (put y a)) true) =
    mass (words (8*d+8*w)) (fun y =>
      trial H cfg (next (Ledger.flip y a)) s e xs (more F u (Ledger.flip y a)) false) := by
  simp only [ih]
  exact head_mass a (fun b => trial H cfg (next b) s e xs (more F u b) false)

/-- Pointwise in the hash key, initial state and protocol tape. Only the fresh tape is summed. -/
theorem trial_eq (P : Plan d w m r) (s : State w) (e : Pool w) (xs : Tape (Raw d w) r)
    (F : Score d w) : trial H cfg P s e xs F true = trial H cfg P s e xs F false := by
  induction P generalizing s e F with
  | done => cases xs; rfl
  | @send n i act next ih =>
    cases xs with
    | cons x xs =>
      unfold trial draws
      rw [mass_tapes,mass_tapes]
      cases go : sendable cfg s.checks (names s.masks) (names e) i with
      | false => simp only [plan,Ideal.steer,transcript,go,Bool.false_eq_true,ite_false,ite_true,
          paint,Ledger.twist]
      | true =>
        cases hd : held s i with
        | true =>
          let u := tag H ((maskOf s.masks i).getD 0) x
          let z := ideal i s.checks (spend s.masks i) (intact (act u) u) x
          simp only [plan,Ideal.steer,transcript,go,hd,Bool.false_eq_true,ite_false,ite_true,
            paint,Ledger.twist,offsets]
          exact advance H cfg (next u) z.2 e xs F u (record z.1) (fun b G => ih u b _ _ xs G)
        | false =>
          let u := tag H ((maskOf e i).getD 0) x
          simp only [plan,Ideal.steer,transcript,go,hd,Bool.false_eq_true,ite_false,ite_true,
            paint,Ledger.twist,offsets]
          exact advance H cfg (next u) (stall s) (spend e i) xs F u none
            (fun b G => ih u b _ _ xs G)
  | @probe n i t next ih =>
    cases xs with
    | cons x xs =>
      unfold trial draws
      rw [mass_tapes,mass_tapes]
      cases go : probable cfg s.checks (names s.masks) (names e) i with
      | false => simp only [plan,Ideal.steer,transcript,go,Bool.false_eq_true,ite_false,ite_true,
          paint,Ledger.twist]
      | true =>
        cases hd : held s i with
        | true =>
          simp only [plan,Ideal.steer,transcript,go,hd,Bool.false_eq_true,ite_false,ite_true,
            paint,Ledger.twist,offsets]
          exact advance H cfg next ⟨spend s.masks i,count s.checks⟩
            ((i,(maskOf s.masks i).getD 0)::e) xs F 0 none (fun b G => ih b _ _ xs G)
        | false =>
          simp only [plan,Ideal.steer,transcript,go,hd,Bool.false_eq_true,ite_false,ite_true,
            paint,Ledger.twist,offsets]
          exact advance H cfg next (stall s) e xs F 0 none (fun b G => ih b _ _ xs G)

variable (ks : List K) (h : K → Hash d w) (P : Net d w m label [] r) (c : Nat)
  (T : Post.Test K d w)

/-- The direct game overwrites every present copy in a slot, even on a faulty trace.
The two games need not agree pointwise on such traces. -/
def experiment (change spec : Bool) :=
  mass (draws d w r) fun ys =>
    let f := offsets ys
    let Q := if change then adapt P f else P
    let check := fun v k => T (if change then showView f v else v) k
    game ks h cfg Q c check (fun _ => 0) spec

theorem swap_coins (F : Ledger.Coins d w r → K → Pool w → Tape (Raw d w) r → Nat) :
    mass (draws d w r) (fun ys => joint2 ks Octet.up [] (fun k p _ =>
      mass (WC.tapes (words (Wd d w)) r) (F ys k p))) =
    joint2 ks Octet.up [] (fun k p _ => mass (WC.tapes (words (Wd d w)) r)
      (fun xs => mass (draws d w r) (fun ys => F ys k p xs))) := by
  unfold joint2 joint
  rw [mass_swap]; apply mass_congr; intro k
  rw [mass_swap]; apply mass_congr; intro p
  rw [mass_swap]; apply mass_congr; intro e
  rw [mass_swap]

/-- Equality with the shifted reference experiment over the full adaptive trace. -/
theorem direct_shift :
    experiment cfg ks h P c T true true =
      mass (draws d w r) (fun ys => game ks h cfg P c T (offsets ys) true) := by
  unfold experiment
  simp only [ite_true,zero_tape]
  unfold game
  simp only [ite_true]
  rw [swap_coins,swap_coins]
  apply mass_congr; intro k
  apply mass_congr; intro p
  apply mass_congr; intro e
  apply mass_congr; intro xs
  simp only [reference,adapt_compile,compiled,show_build,exhibit_build]
  exact trial_eq (h k) cfg (compile P []) ⟨p,c⟩ [] xs
    (fun book pool => flag (T (build P book pool) k))

theorem exact_reference (a b : Bool) :
    experiment cfg ks h P c T a true = experiment cfg ks h P c T b true := by
  have fixed (v : Bool) : experiment cfg ks h P c T v true =
      (draws d w r).length *
      Ideal.score ks h cfg (compile P []) c Octet.up [] (fun book k p => flag (T (build P book p) k)) := by
    cases v with
    | true => rw [direct_shift]; simp only [ideal_exact,mass_const]
    | false =>
      unfold experiment
      simp only [Bool.false_eq_true,ite_false,ideal_exact,mass_const]
  rw [fixed a,fixed b]

def cost (d w n : Nat) :=
  (2 * Post.budget (wire cfg) c n * R d w + Post.budget (wire cfg) c n * N w) *
    total2 (d := d) (w := w) ks Octet.up [] n

theorem compare_direct (strict : cfg.strict = true) (hl : label.length = 8)
    {share : Nat} (xu : AuthRound.ExactXU ks h share) (change a b : Bool) :
    N w * R d w * experiment cfg ks h P c T change a ≤
    N w * R d w * experiment cfg ks h P c T change b + (draws d w r).length * cost cfg ks c d w r := by
  unfold experiment
  apply Post.sum_cost; intro ys
  let f := offsets ys
  let Q := if change then adapt P f else P
  let check := fun v k => T (if change then showView f v else v) k
  apply Nat.le_trans (Nat.mul_le_mul_left _ (compare ks h cfg Q c check strict hl (fun _ => 0) a b))
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (onward_limit cfg xu strict _ c Octet.up [] _) _

theorem both (strict : cfg.strict = true) (hl : label.length = 8)
    {share : Nat} (xu : AuthRound.ExactXU ks h share) (a b : Bool) :
    N w * R d w * experiment cfg ks h P c T a false ≤
    N w * R d w * experiment cfg ks h P c T b false +
      (draws d w r).length * (2 * cost cfg ks c d w r) := by
  have left := compare_direct cfg ks h P c T strict hl xu a false true
  have right := compare_direct cfg ks h P c T strict hl xu b true false
  rw [exact_reference cfg ks h P c T a b] at left
  rw [Nat.two_mul,Nat.mul_add,← Nat.add_assoc]
  exact Nat.le_trans left (Nat.add_le_add_right right _)

/-- Profile 6, ordinary versus direct uniform replacement, in either direction. -/
theorem wide_direct (net : Net 1024 16 m label [] r) (strict : cfg.strict = true)
    (hl : label.length = 8) (test : Post.Test Bytes 1024 16) (a b : Bool) :
    let score := experiment cfg (byteKeys 1104) Post.wideHash net c test
    N 16 * R 1024 16 * score a false ≤ N 16 * R 1024 16 * score b false +
      (draws 1024 16 r).length * (2 * bound6 cfg c r) :=
  both cfg _ _ net c test strict hl Post.wide_xu a b


open Post (SplitTape independentDraws)

/-- The public shares can be used by both the strategy and the final test. -/
def sampledDirect (schedule : SplitTape r → Wide label r)
    (test : SplitTape r → Post.Test Bytes 1024 16) (change : Bool) :=
  mass (draws 1024 16 r) fun ys =>
    let f := offsets ys
    sampled (fun z => if change then adapt (schedule z) f else schedule z) cfg c
      (fun z v k => flag (test z (if change then showView f v else v) k))

theorem separate_draws (schedule : SplitTape r → Wide label r)
    (test : SplitTape r → Post.Test Bytes 1024 16) (change : Bool) :
    sampledDirect cfg c schedule test change =
      mass (independentDraws r) fun z =>
        experiment cfg (byteKeys 1104) Post.wideHash (schedule z) c (test z) change false := by
  unfold sampledDirect experiment
  rw [mass_swap (independentDraws r)]
  apply mass_congr; intro ys
  rw [sampled_eq]
  simp only [zero_tape,joint2_nil,Bool.false_eq_true,ite_false]

/-- Direct replacement with the actual 2192-byte layout of each honest send. -/
theorem sender_direct (hl : label.length = 8) (P : Live.Schedule r)
    (strict : cfg.strict = true) (test : SplitTape r → Post.Test Bytes 1024 16) (a b : Bool) :
    let value := sampledDirect cfg c (launch hl P) test
    N 16 * R 1024 16 * value a ≤ N 16 * R 1024 16 * value b +
      (independentDraws r).length * ((draws 1024 16 r).length * (2 * bound6 cfg c r)) := by
  dsimp only
  rw [separate_draws,separate_draws]
  apply Post.sum_cost; intro ys
  exact wide_direct cfg c _ strict hl _ a b

open Ledger.Demo

def choice : Net 1 1 1 testLabel [] 2 :=
  .step 8 (Post.outbound rfl 8 (by decide) (by decide) (0,0) 0 (Post.echoAt 8)) fun _ a => by
    change Net 1 1 1 testLabel [] 1
    exact if a.map Prod.snd = some 0 then
      .step 9 (Post.outbound rfl 9 (by decide) (by decide) (0,0) 0 (Post.echoAt 9)) fun _ _ => .done
    else
      .step 10 (Post.outbound rfl 10 (by decide) (by decide) (0,0) 0 (Post.echoAt 10)) fun _ _ => .done

def path (first : Chunk 1 1) :=
  let f := fun i : Nat => if i = 0 then first else 7
  let v := showView f (real tinyHash ⟨none,true⟩ (adapt choice f) testStock
    (.cons (assemble 23 17 18) (.cons 0 .nil)))
  ((logOf choice v.1).map (·.id),v.2.1)

/-- The first draw selects the next root. Both sender credits use the explicit draws. -/
theorem feedback :
    path 0 = ([8,9],[some 0,some 7]) ∧ path 1 = ([8,10],[some 1,some 7]) := by
  decide +kernel

/-- Replacing two unequal copies erases a difference that a common shift preserves. -/
theorem unequal_copies :
    let v : PairView 1 1 := ([(0,some ([],0))],[some 1],[])
    (showView (fun _ => 2) v).2.1 = [some 2] ∧
      (Live.exhibit (fun _ => 2) v).2.1 = [some 3] := by
  decide +kernel

end Direct
end Retry.Renewal.Onward
