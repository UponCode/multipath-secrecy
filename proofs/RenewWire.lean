import Refresh

set_option autoImplicit false

/-!
# From edited shares to consecutive fresh-buffer byte windows

Only the decision and successor state are carried across canonical batches.
The last route's value share is unread. The first m values can be fixed
and public. All tag shares may be disclosed because their masks are fixed
and the plan already receives the whole tag. The plan can choose edits
based on the current tag and all previous reports. The abstract Action
bound also covers any route order satisfying its two aggregate equations.
-/

namespace Retry.Renewal
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

open Multipath (combine snoc)
open AuthRound (deliver)

theorem snoc_sum {L n : Nat} (xs : Tape (BitVec L) n) (x : BitVec L) :
    combine (snoc xs x) = combine xs ^^^ x := by
  induction xs with
  | nil => simp [snoc,combine]
  | cons b bs ih => simp [snoc,combine,ih,BitVec.xor_assoc]

theorem edited_snoc {L n : Nat} (es : Tape (Edit L) n) (e : Edit L)
    (xs : Tape (BitVec L) n) (x : BitVec L) :
    deliver (snoc es e) (snoc xs x) = snoc (deliver es xs) (e.apply x) := by
  induction es with
  | nil => cases xs; rfl
  | cons a as ih =>
    cases xs with
    | cons b bs => simp only [snoc,deliver,ih]

def aggregate {L n : Nat} (xs : Tape (BitVec L) n) (es : Tape (Edit L) n)
    (last : Edit L) : Edit L :=
  let c := combine (deliver es xs)
  match last with
  | .shift delta => .shift (c ^^^ combine xs ^^^ delta)
  | .overwrite y => .overwrite (c ^^^ y)

theorem aggregate_eq {L n : Nat} (xs : Tape (BitVec L) n) (es : Tape (Edit L) n)
    (last : Edit L) (x : BitVec L) :
    combine (deliver (snoc es last) (Multipath.split x xs)) =
      (aggregate xs es last).apply x := by
  rw [Multipath.split,edited_snoc,snoc_sum]
  cases last with
  | overwrite => rfl
  | shift delta =>
    simp only [aggregate,Edit.apply,BitVec.xor_assoc]
    rw [← BitVec.xor_assoc,BitVec.xor_comm _ x,BitVec.xor_assoc]

def channels (u : Pad w) (shares : Tape (Raw d w) m) (parts : Tape (Pad w) m)
    (es : Tape (Edit (Wd d w)) m) (last : Edit (Wd d w))
    (te : Tape (Edit (8*w)) (m+1)) : Action d w m where
  edit := aggregate shares es last
  claimed := combine (deliver te (Multipath.split u parts))
  body x := zipT (deliver (snoc es last) (Multipath.split x shares))
    (deliver te (Multipath.split u parts))
  value_eq x := by rw [firsts_zipT,aggregate_eq]
  tag_eq x := by rw [seconds_zipT]

def passAll (u : Pad w) (shares : Tape (Raw d w) m) (parts : Tape (Pad w) m) :
    Action d w m where
  edit := .shift 0
  claimed := u
  body x := zipT (Multipath.split x shares) (Multipath.split u parts)
  value_eq x := by rw [firsts_zipT,Multipath.combine_split,Edit.apply]; exact BitVec.xor_zero.symm
  tag_eq x := by rw [seconds_zipT,Multipath.combine_split]

/-- The actual envelope parser, assembler and receiver on one full batch. -/
def bytesStep (H : Hash d w) (cfg : Config) (label : Bytes) (s : State w) (i : Nat)
    (t : Tuple d w m) : Decision d w × State w :=
  let z := window m H cfg label [] s (envelopes d w label i 0 t)
  match z.outcome with
  | .complete _ dec => (dec,z.state)
  | .incomplete => (.noMask,z.state)

theorem bytes_exact (H : Hash d w) (cfg : Config) (label : Bytes) (s : State w)
    (i : Nat) (t : Tuple d w m) (hl : label.length = 8)
    (lo : 8 ≤ i) (hi : i < 2^31) (routes : m+1 ≤ 256) :
    bytesStep H cfg label s i t = decideRound H cfg s i t := by
  unfold bytesStep
  have hi32 : i < 2^32 := by omega
  generalize he : envelopes d w label i 0 t = inputs
  have hpar : parsed d w m label inputs = Frames.framesOf i 0 t := by
    rw [← he]; exact parsed_envelopes label i hl lo hi32 0 t (by omega) (by omega)
  have whole : Frames.gather i (m+1) 0 (Frames.framesOf i 0 t) = some t := by
    simpa using Frames.gather_whole i 0 t []
  generalize hw : window m H cfg label [] s inputs = z
  dsimp only
  cases ho : z.outcome with
  | incomplete =>
    have no := (window_incomplete inputs [] s [] z (represents_nil _)
      (nonefull_nil _ (Nat.succ_pos m)) hw ho).2.2.2 i
    rw [List.nil_append,hpar,whole] at no
    contradiction
  | complete j dec =>
    obtain ⟨_,_,_,⟨x,f,hx,hf,hj⟩,t',ht,hd,_,_⟩ :=
      window_complete inputs [] s [] z j dec (represents_nil _)
        (nonefull_nil _ (Nat.succ_pos m)) hw ho
    have xin := List.mem_of_getElem? hx
    rw [← he] at xin
    have eq := envelopes_name label i hl lo hi32 0 t x f (by omega) (by omega) xin hf
    have ji := hj.symm.trans eq
    clear hj
    subst j
    have tt : t' = t := by
      rw [List.nil_append] at ht
      have e := gather_append_some i (parsed d w m label (inputs.take z.used))
        (parsed d w m label (inputs.drop z.used)) (m+1) 0 t' ht
      have cat : parsed d w m label (inputs.take z.used) ++
          parsed d w m label (inputs.drop z.used) = parsed d w m label inputs := by
        simp only [parsed]; rw [← List.filterMap_append,List.take_append_drop]
      rw [cat,hpar,whole] at e
      exact (Option.some.inj e).symm
    subst t'
    exact hd.symm

variable {r : Nat}

/-- Byte-level event. Each batch starts with an empty assembly buffer.
Only the receiver state survives between batches. -/
def wireFails (H : Hash d w) (cfg : Config) (label : Bytes) (probe : Bool) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → Bool
  | _, .done g, s, .nil => hit probe s.masks g
  | _, .step i act next, s, .cons x xs =>
    if valid (wire cfg) s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let got := bytesStep H cfg label s i (A.body x)
      let want := ideal i s.checks (spend s.masks i) (intact A u) x
      if snapshot got = snapshot want then
        wireFails H cfg label probe (next u (observeStep got.1)) got.2 xs
      else true
    else false

theorem wire_eq (H : Hash d w) (cfg : Config) (label : Bytes) (probe : Bool)
    (P : Tree d w m r) (s : State w) (xs : Tape (Raw d w) r)
    (hl : label.length = 8) (routes : m+1 ≤ 256) :
    wireFails H cfg label probe P s xs = fails H (wire cfg) probe P s xs := by
  induction P generalizing s with
  | done g => cases xs; rfl
  | step i act next ih =>
    cases xs with
    | cons x xs =>
      by_cases go : valid (wire cfg) s.checks (s.masks.map Prod.fst) i = true
      · have cond := of_decide_eq_true go
        have hi : i < 2^31 := cond.2.1.resolve_right (by simp [wire])
        have eq := fun t : Tuple d w m => bytes_exact H cfg label s i t hl cond.1 hi routes
        simp only [wireFails,fails,ite_true,eq,execute,hi,wire,ih]
      · simp only [wireFails,fails,ite_eq_right go]

def wireBad (ks : List K) (h : K → Hash d w) (cfg : Config) (label : Bytes)
    (probe : Bool) (P : Tree d w m r) (c : Nat) (ns : List Nat) :=
  joint ks ns (fun k p => mass (WC.tapes (words (Wd d w)) r)
    fun xs => flag (wireFails (h k) cfg label probe P ⟨p,c⟩ xs))

theorem same_count (ks : List K) (h : K → Hash d w) (cfg : Config) (label : Bytes)
    (probe : Bool) (P : Tree d w m r) (c : Nat) (ns : List Nat)
    (hl : label.length = 8) (routes : m+1 ≤ 256) :
    wireBad ks h cfg label probe P c ns = bad ks h (wire cfg) probe P c ns := by
  unfold wireBad bad losses
  simp only [fun k s xs => wire_eq (h k) cfg label probe P s xs hl routes]

theorem pilot3_bytes (cfg : Config) (label : Bytes) (probe : Bool)
    (P : Tree 1024 8 2 r) (c : Nat) (hl : label.length = 8) :
    2^64 * 2^8448 * wireBad (byteKeys 1064) pilot3Hash cfg label probe P c Octet.up ≤
      ((r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
  rw [same_count _ _ _ _ _ _ _ _ hl (by decide)]
  exact pilot3_renewal probe c cfg P

theorem count_spent (p : Pool w) (i : Nat) :
    (spend p i).length + (p.map Prod.fst).count i = p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    by_cases eq : j = i
    · subst j
      rw [spend,ite_eq_left rfl,List.map_cons,List.count_cons_self,List.length_cons]
      omega
    · rw [spend,ite_eq_right eq,List.map_cons,List.count_cons_of_ne eq,List.length_cons,
        List.length_cons]
      omega

theorem spend_sub (p : Pool w) (i j : Nat) (h : j ∈ (spend p i).map Prod.fst) :
    j ∈ p.map Prod.fst := by
  induction p with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨k,a⟩ := x
    by_cases e : k = i
    · rw [spend,ite_eq_left e] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [spend,ite_eq_right e,List.map_cons] at h
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)

def readyFor (p : Pool w) (i : Nat) :=
  8 ≤ i ∧ (p.map Prod.fst).count i = 1 ∧ ∀ j ∈ p.map Prod.fst, j < 2*i

theorem both_children (p : Pool w) (i c : Nat) (x : Raw d w)
    (ready : readyFor p i) :
    let q := (ideal i c (spend p i) true x).2.masks
    readyFor q (2*i) ∧ readyFor q (2*i+1) ∧ q.length = p.length + 1 := by
  have smaller : ∀ j ∈ (spend p i).map Prod.fst, j < 2*i :=
    fun j h => ready.2.2 j (spend_sub _ _ _ h)
  have lt := ready.1
  have e : ((spend p i).map Prod.fst).count (2*i) = 0 :=
    List.count_eq_zero.mpr (fun h => Nat.lt_irrefl _ (smaller _ h))
  have f : ((spend p i).map Prod.fst).count (2*i+1) = 0 :=
    List.count_eq_zero.mpr (fun h => by have t := smaller _ h; omega)
  have len := count_spent p i
  rw [ready.2.1] at len
  simp only [ideal,ite_true,readyFor,List.map_cons,List.length_cons,List.count_cons_self,
    List.count_cons_of_ne (show 2*i+1 ≠ 2*i by omega),
    List.count_cons_of_ne (show 2*i ≠ 2*i+1 by omega),e,f,List.mem_cons]
  refine ⟨⟨by omega,trivial,?_⟩,⟨by omega,trivial,?_⟩,by omega⟩
  all_goals
    intro j hj
    rcases hj with h|h|h
    · omega
    · omega
    · have b := smaller j h; omega

def isLive (p : Pool w) (i : Nat) : Prop := (p.map Prod.fst).count i = 1

theorem root_ready (p : Pool w) (hp : p ∈ stocks w Octet.up) (i : Nat)
    (lo : 8 ≤ i) (hi : i < 16) : readyFor p i := by
  rw [readyFor,stock_names _ _ hp]
  have nd : Octet.up.Nodup := by decide
  have mem : i ∈ Octet.up := by simp [Octet.up]; omega
  refine ⟨lo,by rw [nd.count,ite_eq_left mem],?_⟩
  intro j hj
  simp [Octet.up] at hj
  omega

theorem exists_pad (p : Pool w) (i : Nat) (h : isLive p i) :
    ∃ a, maskOf p i = some a := by
  have mem := List.count_pos_iff.mp (show (p.map Prod.fst).count i > 0 by
    rw [show (p.map Prod.fst).count i = 1 from h]; decide)
  clear h
  induction p with
  | nil => simp at mem
  | cons q p ih =>
    obtain ⟨j,b⟩ := q
    by_cases eq : j = i
    · exact ⟨b,by simp [maskOf,eq]⟩
    · rw [maskOf,ite_eq_right eq]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

def nextName (i : Nat) (b : Bool) := 2*i + b.toNat

def honestTree (shares : Tape (Raw d w) m) (parts : Tape (Pad w) m) :
    {n : Nat} → Nat → Tape Bool n → Tree d w m n
  | _, _, .nil => .done none
  | _, i, .cons b bs =>
      .step i (fun u => passAll u shares parts)
        (fun _ _ => honestTree shares parts (nextName i b) bs)

/-- None denotes early termination or refusal, not success by default. -/
def finish (H : Hash d w) (cfg : Rules) :
    {n : Nat} → Tree d w m n → State w → Tape (Raw d w) n → Option (State w)
  | _, .done _, s, .nil => some s
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let got := execute H cfg s i ((act u).body x)
      if (observeStep got.1).isSome then
        finish H cfg (next u (observeStep got.1)) got.2 xs
      else none
    else none

def admissible (cfg : Rules) : {n : Nat} → Nat → Nat → Tape Bool n → Prop
  | _, _, _, .nil => True
  | _, i, c, .cons b bs => (i < 2^31 ∨ cfg.abstractNames = true) ∧
      atLimit cfg.cfg c = false ∧ admissible cfg (nextName i b) (count c) bs

theorem full_path (H : Hash d w) (cfg : Rules) (shares : Tape (Raw d w) m)
    (parts : Tape (Pad w) m) (i : Nat) (bs : Tape Bool r) (s : State w)
    (xs : Tape (Raw d w) r) (ready : readyFor s.masks i)
    (ok : admissible cfg i s.checks bs) :
    let P := honestTree shares parts i bs
    fails H cfg false P s xs = false ∧
      ∃ z, finish H cfg P s xs = some z ∧ z.masks.length = s.masks.length + r ∧
        z.checks = s.checks + r := by
  induction bs generalizing s i with
  | nil =>
    cases xs
    exact ⟨rfl,s,rfl,rfl,rfl⟩
  | @cons n b bs ih =>
    cases xs with
    | cons x xs =>
      rw [admissible] at ok
      obtain ⟨a,ha⟩ := exists_pad s.masks i ready.2.1
      have v : valid cfg s.checks (s.masks.map Prod.fst) i = true :=
        decide_eq_true ⟨ready.1,ok.1,ready.2.1,ok.2.1⟩
      let u := tag H a x
      have eq := actual_step H u (passAll u shares parts) x s cfg i ok.1 ok.2.1
        (by unfold untag u tag; rw [xor_cancel_left]; exact ha)
        (by simp [anomalous,intact,passAll])
      have keep : intact (passAll u shares parts) u = true := by simp [intact,passAll]
      rw [keep] at eq
      let z := (ideal i s.checks (spend s.masks i) true x).2
      have both := both_children s.masks i s.checks x ready
      have next : readyFor z.masks (nextName i b) := by
        cases b
        · exact both.1
        · exact both.2.1
      obtain ⟨safe,t,ht,l,c⟩ := ih (nextName i b) z xs next ok.2.2
      have len : z.masks.length = s.masks.length + 1 := both.2.2
      have ch : z.checks = s.checks + 1 := rfl
      have yes : (observeStep (ideal i s.checks (spend s.masks i) true x).1).isSome = true :=
        rfl
      unfold u at eq keep
      simp only [honestTree,fails,finish,v,ite_true,ha,Option.getD_some,eq,keep,yes]
      exact ⟨safe,t,ht,by omega,by omega⟩

theorem no_cut (i c : Nat) (bs : Tape Bool r) : admissible unlimited i c bs := by
  induction bs generalizing i c with
  | nil => trivial
  | cons b bs ih => exact ⟨Or.inr rfl,rfl,ih _ _⟩

theorem abstract_run (H : Hash d w) (shares : Tape (Raw d w) m)
    (parts : Tape (Pad w) m) (i : Nat) (bs : Tape Bool r) (p : Pool w)
    (xs : Tape (Raw d w) r) (hp : p ∈ stocks w Octet.up) (lo : 8 ≤ i) (hi : i < 16) :
    ∃ z, finish H unlimited (honestTree shares parts i bs) ⟨p,0⟩ xs = some z ∧
      z.masks.length = 8 + r ∧ z.checks = r := by
  obtain ⟨z,e,l,c⟩ := (full_path H unlimited shares parts i bs ⟨p,0⟩ xs
    (root_ready p hp i lo hi) (no_cut ..)).2
  have len : p.length = 8 := by rw [← List.length_map (f := Prod.fst),stock_names _ _ hp]; rfl
  exact ⟨z,e,by simpa only [len] using l,by simpa using c⟩

theorem wire_room (strict : Bool) (i c : Nat) (bs : Tape Bool r)
    (room : (i+1) * 2^r ≤ 2^32) :
    admissible (wire ⟨none,strict⟩) i c bs := by
  induction bs generalizing i c with
  | nil => trivial
  | @cons n b bs ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at room
    have h : i+1 ≤ (i+1)*2^n :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
    refine ⟨Or.inl (by omega),rfl,ih _ _ ?_⟩
    have bound : nextName i b + 1 ≤ 2*(i+1) := by
      cases b <;> simp [nextName] <;> omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) room

/-- Every choice of left/right successor for 28 steps starting at any
root is feasible with no cap. The last two pads can be stored, but neither
of those names can itself start a wire round. -/
theorem wire_run (H : Hash d w) (strict : Bool) (shares : Tape (Raw d w) m)
    (parts : Tape (Pad w) m) (i : Nat) (bs : Tape Bool r) (p : Pool w)
    (xs : Tape (Raw d w) r) (hp : p ∈ stocks w Octet.up) (lo : 8 ≤ i) (hi : i < 16)
    (levels : r ≤ 28) :
    ∃ z, finish H (wire ⟨none,strict⟩) (honestTree shares parts i bs) ⟨p,0⟩ xs = some z ∧
      z.masks.length = 8 + r ∧ z.checks = r := by
  have room : (i+1)*2^r ≤ 2^32 := by
    have p2 : 2^r ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) levels
    exact Nat.le_trans (Nat.mul_le_mul (show i+1 ≤ 16 by omega) p2) (by decide)
  obtain ⟨z,e,l,c⟩ := (full_path H _ shares parts i bs ⟨p,0⟩ xs
    (root_ready p hp i lo hi) (wire_room strict i 0 bs room)).2
  have len : p.length = 8 := by rw [← List.length_map (f := Prod.fst),stock_names _ _ hp]; rfl
  exact ⟨z,e,by simpa only [len] using l,by simpa using c⟩

def afterPath : {n : Nat} → Nat → Tape Bool n → Nat
  | _, i, .nil => i
  | _, i, .cons b bs => afterPath (nextName i b) bs

theorem path_lower (i : Nat) (bs : Tape Bool r) :
    i * 2^r ≤ afterPath i bs := by
  induction bs generalizing i with
  | nil => simp [afterPath]
  | cons b bs ih =>
    rw [afterPath,Nat.pow_succ',← Nat.mul_assoc]
    apply Nat.le_trans _ (ih _)
    exact Nat.mul_le_mul_right _ (by unfold nextName; omega)

theorem no_29th (cfg : Config) (c i : Nat) (bs : Tape Bool 28) (lo : 8 ≤ i)
    (ns : List Nat) : valid (wire cfg) c ns (afterPath i bs) = false := by
  have h := Nat.le_trans (Nat.mul_le_mul_right _ lo) (path_lower i bs)
  have ge : 2^31 ≤ afterPath i bs := h
  simp [valid,wire,Nat.not_lt.mpr ge]

theorem name_budget : widthBudget 28 = 2147483640 := by decide

end Retry.Renewal
