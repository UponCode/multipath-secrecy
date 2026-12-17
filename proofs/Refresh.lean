import Octet

set_option autoImplicit false

/-!
# Sequential renewal of the receiver's mask reserve

One hash key throughout, eight independent uniform initial pads for the pilot,
and a fresh independent uniform raw word for each attempted check. The plan
chooses a live name after prior feedback. It sees even the masked tag and can
shift or replace the aggregate raw word and set the delivered tag arbitrarily.
The next plan sees the tag and an ACK or refusal, never the new pads.
Each step is one complete set on that name. An invalid request ends this
experiment. This does not model concurrent sends, cross-name reassignment,
partial overwrite, lost confirmations or persistence.

Wire steps use decideRound. The abstract extension permits natural names.
The ideal spends one pad, grants both children
on a neutral edit with a correct tag, and otherwise refuses. Even a lucky
whole replacement by the original word is charged. The first disagreement
of decision, material, confirmation, counter or reserve is a failure.
With probe enabled the event also includes one successful terminal guess.
The induction compares counts against an ideal fresh reserve. It does not
assert that the real key or pads remain exactly uniform after rejections.
-/

namespace Retry.Renewal
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

abbrev Pool (w : Nat) := List (Nat × Pad w)
abbrev Head (d w : Nat) := BitVec ((8*d + 8*w) + 8*w)
def N (w : Nat) := 2^(8*w)
def R (d w : Nat) := 2^(Wd d w)
def O (d w : Nat) := 2^((8*d + 8*w) + 8*w)

def assemble (o : Head d w) (a b : Pad w) : Raw d w := joinKey o (joinKey a b)

theorem split_size : R d w = O d w * (N w * N w) := by
  unfold R O N Wd
  rw [Nat.pow_add, Nat.pow_add 2 (8*w) (8*w)]

theorem fields (o : Head d w) (a b : Pad w) :
    Pilot.derive (assemble o a b) =
      (⟨Data.chunkOf o,Data.confOf o,a,b⟩ : Mat d w) := by
  simp [Pilot.derive,assemble,maskOne,maskTwo,KeyGrowth.outOf_joinKey,KeyGrowth.padOf_joinKey]

theorem split_raw (F : Raw d w → Nat) :
    mass (words (Wd d w)) F = mass (words ((8*d+8*w)+8*w)) (fun o =>
      mass (words (8*w)) fun a => mass (words (8*w)) fun b => F (assemble o a b)) := by
  rw [KeyGrowth.mass_split (g := (8*d+8*w)+8*w) (w := 8*w+8*w)]
  apply mass_congr
  intro o
  exact KeyGrowth.mass_split (fun t => F (joinKey o t))

/-- Joint count for any test of the two child masks at a fixed public filter
on the high fields. In particular the filter may inspect the ACK. -/
theorem child_hidden (test : Head d w → Nat) (F : Pad w → Pad w → Nat) :
    mass (words (Wd d w)) (fun x => test (KeyGrowth.outOf x) *
      F (Pilot.derive (d := 8*d) (v := 8*w) (c := 8*w) (w := 8*w) x).first (maskTwo x)) =
    mass (words ((8*d+8*w)+8*w)) test *
      mass (words (8*w)) (fun a => mass (words (8*w)) (F a)) := by
  rw [split_raw,← mass_scale]
  apply mass_congr
  intro o
  simp only [assemble,Pilot.derive,maskOne,maskTwo,KeyGrowth.outOf_joinKey,
    KeyGrowth.padOf_joinKey,mass_scale_left]

/-- The same key is retained. The sender may reveal the whole masked tag u.
The receiver gets a complete tuple. Its aggregate value is allowed a shift or
a whole replacement, and the aggregate tag can be set arbitrarily. -/
structure Action (d w m : Nat) where
  edit : Edit (Wd d w)
  claimed : Pad w
  body : Raw d w → Tuple d w m
  value_eq : ∀ x, Multipath.combine (firsts (body x)) = edit.apply x
  tag_eq : ∀ x, Multipath.combine (seconds (body x)) = claimed

def intact (A : Action d w m) (u : Pad w) : Bool :=
  match A.edit with
  | .shift delta => decide (delta = 0 ∧ A.claimed = u)
  | .overwrite _ => false

def ideal (i : Nat) (c : Nat) (rest : Pool w) (pass : Bool) (x : Raw d w) :
    Decision d w × State w :=
  if pass then
    let z : Mat d w := Pilot.derive x
    (.accepted z (legitimate i x).2,
      ⟨(2*i,z.first)::(2*i+1,z.second)::rest,count c⟩)
  else (.badTag,⟨rest,count c⟩)

def observeStep (r : Decision d w) : Option Bytes :=
  match r with
  | .accepted _ bs => some bs
  | _ => none

def untag (H : Hash d w) (u : Pad w) (x : Raw d w) := H x ^^^ u

def anomalous (H : Hash d w) (u : Pad w) (A : Action d w m) (x : Raw d w) : Bool :=
  !(intact A u) && decide (tag H (untag H u x) (A.edit.apply x) = A.claimed)

/-- When abstractNames is true the experiment continues on natural
names beyond the wire limit. The name is known to the plan. In this
extension the four-byte field in a reply is merely a deterministic low
word. It is never used for lookup. No wire encoding is claimed there. -/
structure Rules where
  cfg : Config
  abstractNames : Bool

def wire (cfg : Config) : Rules := ⟨cfg,false⟩
def unlimited : Rules := ⟨⟨none,true⟩,true⟩

def execute (H : Hash d w) (rules : Rules) (s : State w) (i : Nat)
    (t : Tuple d w m) : Decision d w × State w :=
  if i < 2^31 then decideRound H rules.cfg s i t
  else if rules.abstractNames then
    let pad := (maskOf s.masks i).getD 0
    match Pilot.receiveVeiled H pad (firsts t) (seconds t) with
    | none => (.badTag,⟨spend s.masks i,count s.checks⟩)
    | some mat => (.accepted mat (bigBytes 4 i ++ toBytes w mat.ack),
        ⟨(2*i,mat.first)::(2*i+1,mat.second)::spend s.masks i,count s.checks⟩)
  else (.noChildren,s)

theorem effective (H : Hash d w) (rules : Rules) (s : State w) (i : Nat)
    (t : Tuple d w m) (hi : i < 2^31 ∨ rules.abstractNames = true)
    (hr : atLimit rules.cfg s.checks = false) (a : Pad w) (hp : maskOf s.masks i = some a) :
    execute H rules s i t =
      match Pilot.receiveVeiled H a (firsts t) (seconds t) with
      | none => (.badTag,⟨spend s.masks i,count s.checks⟩)
      | some mat => (.accepted mat (bigBytes 4 i ++ toBytes w mat.ack),
          ⟨(2*i,mat.first)::(2*i+1,mat.second)::spend s.masks i,count s.checks⟩) := by
  by_cases hn : i < 2^31
  · rw [execute,ite_eq_left hn]
    exact decide_check H rules.cfg s i t hn hr a hp
  · simp [execute,hn,hi.resolve_left hn,hp]

theorem actual_step (H : Hash d w) (u : Pad w) (A : Action d w m) (x : Raw d w)
    (s : State w) (cfg : Rules) (i : Nat) (hi : i < 2^31 ∨ cfg.abstractNames = true)
    (hr : atLimit cfg.cfg s.checks = false) (hp : maskOf s.masks i = some (untag H u x))
    (ok : anomalous H u A x = false) :
    execute H cfg s i (A.body x) =
      ideal i s.checks (spend s.masks i) (intact A u) x := by
  rw [effective H cfg s i _ hi hr _ hp]
  unfold Pilot.receiveVeiled Pilot.receive
  rw [A.value_eq,A.tag_eq]
  cases e : intact A u with
  | false =>
    have ne : tag H (untag H u x) (A.edit.apply x) ≠ A.claimed := by
      simpa [anomalous,e] using ok
    rw [ite_eq_right ne]; rfl
  | true =>
    have same : A.edit.apply x = x ∧ A.claimed = u := by
      unfold intact at e
      cases a : A.edit with
      | overwrite y => simp [a] at e
      | shift y =>
        simp [a] at e
        simp [AuthRound.Edit.apply,e]
    simp [same.1,same.2,tag,untag,xor_cancel_left,ideal,legitimate]

def guessRaw (A : Action d w m) : Raw d w :=
  match A.edit with
  | .shift _ => 0
  | .overwrite z => z

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU keys hash share)

include xu in
theorem key_charge (u : Pad w) (A : Action d w m) (x : Raw d w) :
    mass keys (fun k => flag (anomalous (hash k) u A x)) ≤
      share + (if x = guessRaw A then 1 else 0) * keys.length := by
  by_cases same : A.edit.apply x = x
  · by_cases hit : x = guessRaw A
    · rw [ite_eq_left hit,Nat.one_mul]
      have ub : ∀ k, flag (anomalous (hash k) u A x) ≤ 1 := by
        intro k; unfold flag; split <;> omega
      have e := mass_mono keys ub
      rw [mass_const,Nat.mul_one] at e
      omega
    · have zero : ∀ k, flag (anomalous (hash k) u A x) = 0 := by
        intro k
        have r : tag (hash k) (untag (hash k) u x) x = u := xor_cancel_left _ _
        unfold anomalous
        rw [same,r]
        cases h : A.edit with
        | overwrite y => simp [h,AuthRound.Edit.apply] at same; simp [guessRaw,h,same] at hit
        | shift y =>
          have yz : y = 0 := by
            have q : x ^^^ y = x := by simpa [h,AuthRound.Edit.apply] using same
            have t := congrArg (fun b => x ^^^ b) q
            simpa [xor_cancel_left] using t
          by_cases eq : A.claimed = u
          · simp [flag,intact,h,yz,eq]
          · simp [flag,Ne.symm eq]
      rw [mass_congr keys zero,mass_const,Nat.mul_zero]
      exact Nat.zero_le _
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [← xu.2 x (A.edit.apply x) same (A.claimed ^^^ u)]
    unfold WC.diffCount
    apply mass_mono
    intro k
    cases e : anomalous (hash k) u A x with
    | false => exact Nat.zero_le _
    | true =>
      have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp e).2
      unfold tag untag at ok
      rw [← BitVec.xor_assoc] at ok
      rw [ite_eq_left ((xor_eq_iff _ _ _).mp ok)]
      exact Nat.le_refl _

def price (d w share keyCount : Nat) := R d w * share + keyCount

include xu in
theorem round_charge (u : Pad w) (A : Action d w m) :
    mass keys (fun k => mass (words (Wd d w)) (fun x => flag (anomalous (hash k) u A x))) ≤
      price d w share keys.length := by
  rw [mass_swap]
  have e := mass_mono (words (Wd d w)) (key_charge xu u A)
  rw [mass_add,mass_const,WC.words_length,mass_scale,one_word,Nat.one_mul] at e
  exact e

/-- All assignments to an ordered list of live names, with independent pads. -/
def stocks (w : Nat) : List Nat → List (Pool w)
  | [] => [[]]
  | i::is => (words (8*w)).flatMap fun a => (stocks w is).map fun s => (i,a)::s

theorem stock_sum (i : Nat) (ns : List Nat) (F : Pool w → Nat) :
    mass (stocks w (i::ns)) F =
      mass (words (8*w)) (fun a => mass (stocks w ns) (fun s => F ((i,a)::s))) := by
  rw [stocks,mass_flatMap]
  exact mass_congr _ fun _ => mass_map ..

theorem stock_size (w : Nat) (ns : List Nat) : (stocks w ns).length = (N w)^ns.length := by
  induction ns with
  | nil => simp [stocks]
  | cons i ns ih =>
    have h := stock_sum i ns (fun _ : Pool w => 1)
    simp only [mass_const,Nat.mul_one,WC.words_length,ih] at h
    rw [h,List.length_cons,Nat.pow_succ']; rfl

theorem stock_names (ns : List Nat) (p : Pool w) (mem : p ∈ stocks w ns) :
    p.map Prod.fst = ns := by
  induction ns generalizing p with
  | nil => simp [stocks] at mem; subst p; rfl
  | cons i ns ih =>
    rw [stocks] at mem
    obtain ⟨a,_,hp⟩ := List.mem_flatMap.mp mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    simp [ih _ hs]

theorem unchanged (p : Pool w) (i : Nat) (h : i ∉ p.map Prod.fst) : spend p i = p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [spend,ite_eq_right (Ne.symm h.1),ih h.2]

/-- Isolate an arbitrary live name while retaining the original order of
all other masks. The tested function need not be symmetric. -/
theorem focus (ns : List Nat) (i : Nat) (once : ns.count i = 1)
    (F : Pool w → Nat) (G : Pad w → Pool w → Nat)
    (law : ∀ p, p ∈ stocks w ns → ∀ a, maskOf p i = some a → F p = G a (spend p i)) :
    mass (stocks w ns) F =
      mass (words (8*w)) (fun a => mass (stocks w (ns.erase i)) (G a)) := by
  induction ns generalizing F G with
  | nil => simp at once
  | cons j ns ih =>
    rw [stock_sum]
    by_cases eq : j = i
    · subst j
      rw [List.erase_cons_head]
      have notin : i ∉ ns := by
        rw [List.count_cons_self] at once
        apply List.count_eq_zero.mp; omega
      apply mass_congr
      intro a
      have e : ∀ p ∈ stocks w ns, F ((i,a)::p) = G a p := by
        intro p hp
        have mem : (i,a)::p ∈ stocks w (i::ns) :=
          List.mem_flatMap.mpr ⟨a,words_mem _,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
        rw [law _ mem a (by simp [maskOf]),spend,ite_eq_left rfl,
          unchanged p i (by rw [stock_names _ _ hp]; exact notin)]
      unfold mass
      rw [List.map_congr_left e]
    · rw [List.count_cons_of_ne eq] at once
      rw [List.erase_cons_tail (by simpa using eq)]
      simp only [stock_sum]
      rw [mass_swap (words (8*w)) (words (8*w)) (fun a b =>
        mass (stocks w (ns.erase i)) (fun p => G a ((j,b)::p)))]
      apply mass_congr
      intro b
      apply ih once
      intro p hp a ha
      have mem : (j,b)::p ∈ stocks w (j::ns) :=
        List.mem_flatMap.mpr ⟨b,words_mem _,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
      rw [law _ mem a (by simp [maskOf,eq,ha]),spend,ite_eq_right eq]

/-- Key and live masks before a check. -/
def joint (ks : List K) (ns : List Nat) (F : K → Pool w → Nat) :=
  mass ks (fun k => mass (stocks w ns) (F k))

def size (w : Nat) (ns : List Nat) := (stocks w ns).length

theorem size_cons (w i : Nat) (ns : List Nat) :
    size w (i::ns) = N w * size w ns := by
  simp only [size,stock_size,List.length_cons,Nat.pow_succ']

theorem size_erase (w i : Nat) (ns : List Nat) (once : ns.count i = 1) :
    size w ns = N w * size w (ns.erase i) := by
  have mem := List.count_pos_iff.mp (show ns.count i > 0 by omega)
  have lt := List.length_pos_of_mem mem
  rw [size,size,stock_size,stock_size,List.length_erase_of_mem mem]
  exact (congrArg ((N w) ^ ·) (show ns.length = ns.length - 1 + 1 by omega)).trans Nat.pow_succ'

def ackOf (i : Nat) (o : Head d w) : Bytes := bigBytes 4 i ++ toBytes w (Data.confOf o)

theorem joint_new (ks : List K) (ns : List Nat) (i : Nat)
    (F : K → Pool w → Nat) :
    joint ks (2*i::(2*i+1)::ns) F =
      mass ks (fun k => mass (stocks w ns) (fun p =>
        mass (words (8*w)) (fun a => mass (words (8*w))
          (fun b => F k ((2*i,a)::(2*i+1,b)::p))))) := by
  unfold joint
  apply mass_congr
  intro k
  simp only [stock_sum]
  rw [mass_swap (stocks w ns) (words (8*w))]
  apply mass_congr
  intro a
  exact mass_swap _ _ _

/-- Exactly the distribution of a refreshed reserve in the ideal
accept branch, for arbitrary tests reading the entire reserve and key. -/
theorem renewal_identity (ks : List K) (ns : List Nat) (i c : Nat)
    (T : Option Bytes → K → Pool w → Nat) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p true x
        T (observeStep out.1) k out.2.masks))) =
    mass (words ((8*d+8*w)+8*w)) (fun o =>
      joint ks (2*i::(2*i+1)::ns) (T (some (ackOf i o)))) := by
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
  simp [ideal,legitimate,fields,observeStep,ackOf]

theorem ideal_tail (ks : List K) (ns : List Nat) (i c : Nat) (pass : Bool)
    (T : Option Bytes → K → Pool w → Nat) (C : Nat)
    (ih : ∀ r ns, joint ks ns (T r) ≤ C * size w ns) :
    mass ks (fun k => mass (stocks w ns) (fun p =>
      mass (words (Wd d w)) (fun x =>
        let out := ideal (d := d) i c p pass x
        T (observeStep out.1) k out.2.masks))) ≤ R d w * C * size w ns := by
  cases pass with
  | false =>
    simp only [ideal,Bool.false_eq_true,ite_false,observeStep,mass_const,WC.words_length,
      mass_scale_left]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih none ns)
  | true =>
    rw [renewal_identity]
    have e := mass_mono (words ((8*d+8*w)+8*w)) (fun o =>
      ih (some (ackOf (d := d) (w := w) i o)) (2*i::(2*i+1)::ns))
    rw [mass_const,WC.words_length,size_cons,size_cons] at e
    rw [split_size]
    apply Nat.le_trans e
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

/-- Uniform cost to cover the suffix if this transition diverges. -/
def allowance (u : Pad w) (A : Action d w m) (i c Z : Nat)
    (T : Option Bytes → K → Pool w → Nat) (h : K → Hash d w) (k : K) (p : Pool w)
    (x : Raw d w) :=
  let out := ideal i c p (intact A u) x
  flag (anomalous (h k) u A x) * Z + T (observeStep out.1) k out.2.masks

include xu in
theorem allowance_sum (ns : List Nat) (u : Pad w) (A : Action d w m) (i c Z C : Nat)
    (T : Option Bytes → K → Pool w → Nat)
    (ih : ∀ r ns, joint keys ns (T r) ≤ C * size w ns) :
    joint keys ns (fun k p => mass (words (Wd d w))
      (allowance u A i c Z T hash k p)) ≤
      (price d w share keys.length * Z + R d w * C) * size w ns := by
  unfold joint
  unfold allowance
  simp only [mass_add]
  rw [Nat.add_mul]
  apply Nat.add_le_add _ (ideal_tail keys ns i c (intact A u) T C ih)
  simp only [mass_const,mass_scale,mass_scale_left]
  rw [Nat.mul_comm _ (size w ns)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (round_charge xu u A))

/-- A plan has a finite checking horizon, not a fixed delivery order.
It chooses a live name, sees its masked tag, and picks one complete tuple.
The next plan sees this tag and the confirmation frame (or refusal).
A leaf may name a remaining mask and make one guess. -/
inductive Tree (d w m : Nat) : Nat → Type where
  | done (guess : Option (Nat × Pad w)) : Tree d w m 0
  | step {r : Nat} (i : Nat) (act : Pad w → Action d w m)
      (next : Pad w → Option Bytes → Tree d w m r) : Tree d w m (r+1)

def valid (cfg : Rules) (c : Nat) (ns : List Nat) (i : Nat) : Bool :=
  decide (8 ≤ i ∧ (i < 2^31 ∨ cfg.abstractNames = true) ∧ ns.count i = 1 ∧ atLimit cfg.cfg c = false)

def hit (probe : Bool) (p : Pool w) : Option (Nat × Pad w) → Bool
  | none => false
  | some (i,a) => probe && decide ((p.map Prod.fst).count i = 1 ∧ maskOf p i = some a)

def detail : Decision d w → Nat × Option (Mat d w × Bytes)
  | .noChildren => (0,none)
  | .noMask => (1,none)
  | .limit => (2,none)
  | .badTag => (3,none)
  | .accepted mat ack => (4,some (mat,ack))

def snapshot (z : Decision d w × State w) := (detail z.1,z.2.masks,z.2.checks)

theorem snapshot_exact (p q : Decision d w × State w) :
    snapshot p = snapshot q ↔ p = q := by
  obtain ⟨a,s,c⟩ := p
  obtain ⟨b,t,n⟩ := q
  cases a <;> cases b <;> simp [snapshot,detail]

/-- The event is the first disagreement of the *actual* local decision
or successor state with the ideal, optionally including a terminal guess.
An invalid name or exhausted counter ends this experiment. -/
def fails (H : Hash d w) (cfg : Rules) (probe : Bool) :
    {r : Nat} → Tree d w m r → State w → Tape (Raw d w) r → Bool
  | _, .done g, s, .nil => hit probe s.masks g
  | _, .step i act next, s, .cons x xs =>
    if valid cfg s.checks (s.masks.map Prod.fst) i then
      let u := tag H ((maskOf s.masks i).getD 0) x
      let A := act u
      let got := execute H cfg s i (A.body x)
      let want := ideal i s.checks (spend s.masks i) (intact A u) x
      if snapshot got = snapshot want then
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

def slots (probe : Bool) (share : Nat) := if probe then share else 0

include xu in
theorem terminal (cfg : Rules) (probe : Bool) (g : Option (Nat × Pad w)) (c : Nat)
    (ns : List Nat) :
    bad keys hash cfg probe (Tree.done (d := d) (m := m) g) c ns ≤ slots probe share * size w ns := by
  have e : bad keys hash cfg probe (Tree.done (d := d) (m := m) g) c ns =
      keys.length * mass (stocks w ns) (fun p => flag (hit probe p g)) := by
    simp only [bad,joint,losses,mass_tapes_zero,fails,mass_const]
  rw [e]
  cases probe with
  | false => cases g <;> simp [hit,flag,mass_const]
  | true =>
    cases g with
    | none => simp [hit,flag,mass_const]
    | some z =>
      obtain ⟨i,a⟩ := z
      by_cases once : ns.count i = 1
      · rw [focus ns i once _ (fun b _ => if b = a then 1 else 0) (by
          intro p hp b hb
          simp [flag,hit,stock_names ns p hp,once,hb])]
        simp only [mass_const,mass_scale_left,one_word,Nat.mul_one]
        rw [size_erase w i ns once,xu.1,Nat.mul_assoc]
        exact Nat.le_refl _
      · have z : mass (stocks w ns) (fun p => flag (hit true p (some (i,a)))) ≤
            mass (stocks w ns) (fun _ => 0) := by
          apply Ticket.mass_mono_mem
          intro p hp
          simp [flag,hit,stock_names ns p hp,once]
        rw [mass_const,Nat.mul_zero] at z
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _

variable (h : K → Hash d w) (cfg : Rules) (probe : Bool)
  (i : Nat) (act : Pad w → Action d w m)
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
  cases e : anomalous (h k) u (act u) x with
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
    have eq := actual_step (h k) u (act u) x ⟨p,c⟩ cfg i cond.2.1 cond.2.2.2 ha e
    simp only [fails,go,ite_true]
    unfold fee allowance
    rw [e]
    simp only [flag,Bool.false_eq_true,ite_false,Nat.zero_mul,Nat.zero_add]
    change mass _ (fun xs => flag (if snapshot (execute (h k) cfg ⟨p,c⟩ i ((act u).body x)) =
      snapshot (ideal i c (spend p i) (intact (act u) u) x) then
        fails (h k) cfg probe (next u (observeStep (execute (h k) cfg ⟨p,c⟩ i
          ((act u).body x)).1)) (execute (h k) cfg ⟨p,c⟩ i ((act u).body x)).2 xs
        else true)) ≤ _
    rw [eq]
    simp only [ite_true]
    cases e' : intact (act u) u <;> exact Nat.le_refl _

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
      (price d w share keys.length * R d w ^ r + R d w * C) * size w ns := by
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
  (r * price d w share keyCount + R d w * slots probe share) * R d w ^ r

include xu in
theorem generations (P : Tree d w m r) (ns : List Nat) :
    R d w * bad keys hash cfg probe P c ns ≤
      cost d w share keys.length r probe * size w ns := by
  induction P generalizing c ns with
  | done g =>
    simp only [cost,Nat.zero_mul,Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (terminal xu cfg probe g c ns)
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

/-- Number of equally weighted draws, including unused suffixes. -/
def total (d w r keyCount : Nat) (ns : List Nat) :=
  keyCount * size w ns * R d w ^ r

theorem total_draws (ks : List K) (ns : List Nat) :
    joint ks ns (fun _ (_ : Pool w) => mass (WC.tapes (words (Wd d w)) r) (fun _ => 1)) =
      total d w r ks.length ns := by
  simp only [joint,total,size,R,mass_const,WC.tapes_length,WC.words_length,Nat.mul_one,
    Nat.mul_assoc]

theorem positive_draws (len : Nat) (pos : 0 < len) (ns : List Nat) :
    0 < total d w r len ns := by
  rw [total,size,stock_size]
  exact Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (Nat.two_pow_pos _)))
    (Nat.pow_pos (Nat.two_pow_pos _))

def extra (probe : Bool) := if probe then 1 else 0

theorem normalize (len share : Nat) (eq : len = share * N w) (ns : List Nat) :
    N w * (cost d w share len r probe * size w ns) =
      ((r + extra probe) * R d w + r * N w) * total d w r len ns := by
  rw [eq]
  have e : slots probe share = extra probe * share := by
    cases probe <;> simp [extra,slots]
  unfold cost price total
  rw [e]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

include xu in
theorem rate (P : Tree d w m r) (ns : List Nat) :
    N w * R d w * bad keys hash cfg probe P c ns ≤
      ((r + extra probe) * R d w + r * N w) * total d w r keys.length ns := by
  rw [Nat.mul_assoc,← normalize probe _ _ xu.1]
  exact Nat.mul_le_mul_left _ (generations xu cfg probe c P ns)

/-- Eight independent initial masks. With one optional guess the
bound is (r+1)/2^64 + r/2^8448; without it, r/2^64 + r/2^8448. -/
theorem pilot3_renewal (cfg : Config) (P : Tree 1024 8 2 r) :
    2^64 * 2^8448 * bad (byteKeys 1064) pilot3Hash (wire cfg) probe P c Octet.up ≤
      ((r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
    have b := rate pilot3_xu (wire cfg) probe c P Octet.up
    unfold N R at b
    simp only [show Wd 1024 8 = 8448 by decide,show 8*8 = 64 by decide] at b
    exact b

theorem pilot3_positive (r : Nat) :
    0 < total 1024 8 r (byteKeys 1064).length Octet.up :=
  positive_draws _ (byte_positive _) _

/-- Budget for all eight roots and the first sixteen children. -/
theorem pilot3_twenty_four (cfg : Config) (P : Tree 1024 8 2 24) :
    2^64 * 2^8448 * bad (byteKeys 1064) pilot3Hash (wire cfg) false P c Octet.up ≤
      (24 * 2^8448 + 24 * 2^64) * total 1024 8 24 (byteKeys 1064).length Octet.up := by
    have b := pilot3_renewal false c cfg P
    simp only [extra,Bool.false_eq_true,ite_false,Nat.add_zero] at b
    exact b

/-- g counts complete levels, with the roots at level zero. -/
def widthBudget (g : Nat) := 8 * (2^g - 1)

theorem level_cost (g : Nat) :
    widthBudget (g+1) = widthBudget g + 8 * 2^g := by
  unfold widthBudget
  rw [Nat.pow_succ]
  have h := Nat.two_pow_pos g
  omega

theorem pilot3_levels (cfg : Config) (g : Nat) (P : Tree 1024 8 2 (widthBudget g)) :
    2^64 * 2^8448 * bad (byteKeys 1064) pilot3Hash (wire cfg) probe P c Octet.up ≤
      ((widthBudget g + extra probe) * 2^8448 + widthBudget g * 2^64) *
        total 1024 8 (widthBudget g) (byteKeys 1064).length Octet.up :=
  pilot3_renewal probe c cfg P

/-- No namespace cutoff. This is the natural-name model only. -/
theorem arbitrary_depth (P : Tree 1024 8 2 r) :
    2^64 * 2^8448 * bad (byteKeys 1064) pilot3Hash unlimited probe P c Octet.up ≤
      ((r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
  have b := rate pilot3_xu unlimited probe c P Octet.up
  unfold N R at b
  simp only [show Wd 1024 8 = 8448 by decide,show 8*8 = 64 by decide] at b
  exact b

end Retry.Renewal
