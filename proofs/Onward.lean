import LiveUse

set_option autoImplicit false

/-!
# Continuation after a missing receiver mask

A separate game from `Live`. The receiver keeps its actual `State`. A second pool `e`
holds masks that the receiver has already spent on an unsolicited check while the sender
may still use them. Every step is one strict receiver check.

* `send i`: the sender uses its mask `i` and the plan sees the masked tag. If the receiver
  holds `i` the step is the earlier check. Otherwise the receiver answers `noMask`, the strict
  counter advances and the sender's mask `i` leaves `e`.
* `probe i t`: a fixed complete set with no hidden input and no tag shown to the plan. If the
  receiver holds `i` the reference refuses and the mask moves to `e`. Otherwise `noMask`.

The reference never lets a probe succeed. A probe that the actual receiver accepts is an
error. Its cost is counted over the uniform mask, not over the hash key.
-/

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)
open Ledger (Book Entry record reply Chunk)
variable {d w m r : Nat} {K : Type}

open Returns (names)

/-- A plan of `r` receiver checks. A sending step sees its masked tag. A probe sees nothing
new before its outcome. Every continuation sees the full entry of the step. -/
inductive Plan (d w m : Nat) : Nat → Type where
  | done : Plan d w m 0
  | send {r : Nat} (i : Nat) (act : Pad w → Action d w m)
      (next : Pad w → Entry d w → Plan d w m r) : Plan d w m (r+1)
  | probe {r : Nat} (i : Nat) (t : Tuple d w m)
      (next : Entry d w → Plan d w m r) : Plan d w m (r+1)

/-- A sending step needs a name in range, held exactly once by one of the two pools, and an
open check. -/
def sendable (cfg : Config) (c : Nat) (bob extra : List Nat) (i : Nat) : Bool :=
  decide (8 ≤ i ∧ i < 2^31 ∧ (bob ++ extra).count i = 1 ∧ atLimit cfg c = false)

/-- A probe needs a name in range, at most one holder and an open check. -/
def probable (cfg : Config) (c : Nat) (bob extra : List Nat) (i : Nat) : Bool :=
  decide (8 ≤ i ∧ i < 2^31 ∧ (bob ++ extra).count i ≤ 1 ∧ atLimit cfg c = false)

def held (s : State w) (i : Nat) : Bool := (maskOf s.masks i).isSome

/-- The receiver's state after a counted check that found no mask. -/
def stall (s : State w) : State w := ⟨s.masks, count s.checks⟩

/-- The receiver accepts a fixed set under mask `a`. -/
def forged (H : Hash d w) (a : Pad w) (t : Tuple d w m) : Bool :=
  (Pilot.receiveVeiled H a (firsts t) (seconds t)).isSome

/-- The actual receiver against the reference, up to the first disagreement. -/
def fails (H : Hash d w) (cfg : Config) :
    {r : Nat} → Plan d w m r → State w → Pool w → Tape (Raw d w) r → Bool
  | _, .done, _, _, .nil => false
  | _, .send i act next, s, e, .cons x xs =>
    if sendable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        let u := tag H ((maskOf s.masks i).getD 0) x
        let got := execute H (wire cfg) s i ((act u).body x)
        let want := ideal i s.checks (spend s.masks i) (intact (act u) u) x
        if snapshot got = snapshot want then fails H cfg (next u (record got.1)) got.2 e xs
        else true
      else
        let u := tag H ((maskOf e i).getD 0) x
        let got := execute H (wire cfg) s i ((act u).body x)
        if snapshot got = snapshot (Decision.noMask, stall s) then
          fails H cfg (next u none) got.2 (spend e i) xs
        else true
    else false
  | _, .probe i t next, s, e, .cons _ xs =>
    if probable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        let got := execute H (wire cfg) s i t
        if snapshot got = snapshot (Decision.badTag, (⟨spend s.masks i, count s.checks⟩ : State w))
        then fails H cfg (next none) got.2 ((i,(maskOf s.masks i).getD 0)::e) xs
        else true
      else
        let got := execute H (wire cfg) s i t
        if snapshot got = snapshot (Decision.noMask, stall s) then
          fails H cfg (next none) got.2 e xs
        else true
    else false

/-- The reference book and final receiver reserve. A probe records the zero tag. -/
def transcript (H : Hash d w) (cfg : Config) :
    {r : Nat} → Plan d w m r → State w → Pool w → Tape (Raw d w) r → Book d w × Pool w
  | _, .done, s, _, .nil => ([],s.masks)
  | _, .send i act next, s, e, .cons x xs =>
    if sendable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        let u := tag H ((maskOf s.masks i).getD 0) x
        let out := ideal i s.checks (spend s.masks i) (intact (act u) u) x
        let a := record out.1
        let z := transcript H cfg (next u a) out.2 e xs
        ((u,a)::z.1,z.2)
      else
        let u := tag H ((maskOf e i).getD 0) x
        let z := transcript H cfg (next u none) (stall s) (spend e i) xs
        ((u,none)::z.1,z.2)
    else ([],s.masks)
  | _, .probe i _ next, s, e, .cons _ xs =>
    if probable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        let z := transcript H cfg (next none) ⟨spend s.masks i, count s.checks⟩
          ((i,(maskOf s.masks i).getD 0)::e) xs
        ((0,none)::z.1,z.2)
      else
        let z := transcript H cfg (next none) (stall s) e xs
        ((0,none)::z.1,z.2)
    else ([],s.masks)

/-- One retrospective candidate per refused or unanswered sending slot. A probe slot has no
sender word and no candidate. -/
def lucky (H : Hash d w) (cfg : Config) :
    {r : Nat} → Plan d w m r → State w → Pool w → Tape (Raw d w) r → Post.Rule d w → Bool
  | _, .done, _, _, .nil, _ => false
  | _, .send i act next, s, e, .cons x xs, g =>
    if sendable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        let u := tag H ((maskOf s.masks i).getD 0) x
        let out := ideal i s.checks (spend s.masks i) (intact (act u) u) x
        let a := record out.1
        let P := next u a
        let tail := (transcript H cfg P out.2 e xs).1
        Post.strike g u a x tail || lucky H cfg P out.2 e xs (Post.later g u a)
      else
        let u := tag H ((maskOf e i).getD 0) x
        let P := next u none
        let tail := (transcript H cfg P (stall s) (spend e i) xs).1
        Post.strike g u none x tail || lucky H cfg P (stall s) (spend e i) xs (Post.later g u none)
    else false
  | _, .probe i _ next, s, e, .cons _ xs, g =>
    if probable cfg s.checks (names s.masks) (names e) i then
      if held s i then
        lucky H cfg (next none) ⟨spend s.masks i, count s.checks⟩
          ((i,(maskOf s.masks i).getD 0)::e) xs (Post.later g 0 none)
      else lucky H cfg (next none) (stall s) e xs (Post.later g 0 none)
    else false

/-! ## Single steps of the actual receiver -/

theorem stalled (H : Hash d w) (cfg : Config) (s : State w) (i : Nat) (t : Tuple d w m)
    (hi : i < 2^31) (room : atLimit cfg s.checks = false) (strict : cfg.strict = true)
    (gone : held s i = false) :
    execute H (wire cfg) s i t = (.noMask, stall s) := by
  have hp : maskOf s.masks i = none := by simpa [held] using gone
  rw [execute,ite_eq_left hi]
  rw [show (wire cfg).cfg = cfg from rfl, decide_noMask H cfg s i t hi (by simp [room]) hp]
  simp [strict,stall]

theorem probe_refused (H : Hash d w) (cfg : Config) (s : State w) (i : Nat) (t : Tuple d w m)
    (hi : i < 2^31) (room : atLimit cfg s.checks = false) (a : Pad w)
    (hp : maskOf s.masks i = some a) (no : forged H a t = false) :
    execute H (wire cfg) s i t = (.badTag, ⟨spend s.masks i, count s.checks⟩) := by
  rw [effective H (wire cfg) s i t (Or.inl hi) room a hp]
  have e : Pilot.receiveVeiled H a (firsts t) (seconds t) = none := by
    simpa [forged] using no
  rw [e]

/-- For a fixed set and key, exactly one mask value makes the receiver accept it. -/
theorem forge_once (H : Hash d w) (t : Tuple d w m) :
    mass (words (8*w)) (fun a => flag (forged H a t)) = 1 := by
  rw [← one_word (Multipath.combine (seconds t) ^^^ H (Multipath.combine (firsts t)))]
  apply mass_congr
  intro a
  have key : WC.tag H a (Multipath.combine (firsts t)) = Multipath.combine (seconds t) ↔
      a = Multipath.combine (seconds t) ^^^ H (Multipath.combine (firsts t)) := by
    unfold WC.tag
    rw [BitVec.xor_comm]
    exact xor_eq_iff _ _ _
  by_cases h : a = Multipath.combine (seconds t) ^^^ H (Multipath.combine (firsts t))
  · have e1 : forged H a t = true := by
      simp only [forged,Pilot.receiveVeiled,Pilot.receive]
      rw [ite_eq_left (key.mpr h)]; rfl
    rw [e1,ite_eq_left h]; rfl
  · have e1 : forged H a t = false := by
      simp only [forged,Pilot.receiveVeiled,Pilot.receive]
      rw [ite_eq_right (fun q => h (key.mp q))]; rfl
    rw [e1,ite_eq_right h]; rfl

/-! ## Counting over both pools -/

def losses (H : Hash d w) (cfg : Config) (P : Plan d w m r) (c : Nat) (p e : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs => flag (fails H cfg P ⟨p,c⟩ e xs)

/-- Key, receiver masks and the sender's extra masks, all independent and uniform. -/
def joint2 (ks : List K) (bob extra : List Nat) (F : K → Pool w → Pool w → Nat) :=
  joint ks bob (fun k p => mass (stocks w extra) (F k p))

def size2 (w : Nat) (bob extra : List Nat) := size w bob * size w extra

def bad (ks : List K) (h : K → Hash d w) (cfg : Config) (P : Plan d w m r) (c : Nat)
    (bob extra : List Nat) :=
  joint2 ks bob extra (fun k p e => losses (h k) cfg P c p e)

theorem budget_step (cfg : Config) (c n : Nat) (room : atLimit cfg c = false) :
    Post.budget (wire cfg) c (n+1) = Post.budget (wire cfg) (count c) n + 1 := by
  cases e : cfg.limit with
  | none => simp [Post.budget,wire,e]
  | some b =>
    simp [atLimit,e] at room
    simp only [Post.budget,wire,e,count]
    omega

theorem zero_joint (ks : List K) (bob extra : List Nat) (F : K → Pool w → Pool w → Nat)
    (z : ∀ k p e, p ∈ stocks w bob → e ∈ stocks w extra → F k p e = 0) :
    joint2 ks bob extra F = 0 := by
  have le : joint2 ks bob extra F ≤ joint2 ks bob extra (fun _ (_ : Pool w) (_ : Pool w) => 0) := by
    apply mass_mono
    intro k
    apply Ticket.mass_mono_mem
    intro p hp
    apply Ticket.mass_mono_mem
    intro e he
    rw [z k p e hp he]
    exact Nat.le_refl _
  have zero : joint2 ks bob extra (fun _ (_ : Pool w) (_ : Pool w) => 0) = 0 := by
    simp [joint2,joint,mass_const]
  omega

variable (h : K → Hash d w) (cfg : Config) (i : Nat) (c : Nat) (bob extra : List Nat)

/-- An unanswered sending step under a name held only by the sender. -/
theorem quiet_send (strict : cfg.strict = true) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Plan d w m r) (k : K) (p e : Pool w)
    (go : sendable cfg c (names p) (names e) i = true) (gone : held ⟨p,c⟩ i = false)
    (x : Raw d w) (xs : Tape (Raw d w) r) :
    fails (h k) cfg (.send i act next) ⟨p,c⟩ e (.cons x xs) =
      fails (h k) cfg (next (tag (h k) ((maskOf e i).getD 0) x) none) ⟨p,count c⟩
        (spend e i) xs := by
  have cond := of_decide_eq_true go
  have st := stalled (h k) cfg ⟨p,c⟩ i ((act (tag (h k) ((maskOf e i).getD 0) x)).body x)
    cond.2.1 cond.2.2.2 strict gone
  simp only [fails,go,gone,ite_true,Bool.false_eq_true,ite_false,st]
  rfl

theorem quiet_probe (strict : cfg.strict = true) (t : Tuple d w m)
    (next : Entry d w → Plan d w m r) (k : K) (p e : Pool w)
    (go : probable cfg c (names p) (names e) i = true) (gone : held ⟨p,c⟩ i = false)
    (x : Raw d w) (xs : Tape (Raw d w) r) :
    fails (h k) cfg (.probe i t next) ⟨p,c⟩ e (.cons x xs) =
      fails (h k) cfg (next none) ⟨p,count c⟩ e xs := by
  have cond := of_decide_eq_true go
  have st := stalled (h k) cfg ⟨p,c⟩ i t cond.2.1 cond.2.2.2 strict gone
  simp only [fails,go,gone,ite_true,Bool.false_eq_true,ite_false,st]
  rfl

theorem live_probe (t : Tuple d w m) (next : Entry d w → Plan d w m r) (k : K) (p e : Pool w)
    (go : probable cfg c (names p) (names e) i = true) (a : Pad w)
    (hp : maskOf p i = some a) (x : Raw d w) (xs : Tape (Raw d w) r) :
    flag (fails (h k) cfg (.probe i t next) ⟨p,c⟩ e (.cons x xs)) ≤
      flag (forged (h k) a t) + flag (fails (h k) cfg (next none) ⟨spend p i,count c⟩
        ((i,a)::e) xs) := by
  have cond := of_decide_eq_true go
  have live : held ⟨p,c⟩ i = true := by simp [held,hp]
  cases f : forged (h k) a t with
  | true => simp [flag]; split <;> omega
  | false =>
    have st := probe_refused (h k) cfg ⟨p,c⟩ i t cond.2.1 cond.2.2.2 a hp f
    simp only [fails,go,live,ite_true,st,hp,Option.getD_some]
    simp [flag]

theorem send_point (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (k : K) (p e : Pool w) (go : sendable cfg c (names p) (names e) i = true) (a : Pad w)
    (hp : maskOf p i = some a) (x : Raw d w) (xs : Tape (Raw d w) r) :
    flag (fails (h k) cfg (.send i act next) ⟨p,c⟩ e (.cons x xs)) ≤
      flag (anomalous (h k) (tag (h k) a x) (act (tag (h k) a x)) x) +
      flag (fails (h k) cfg (next (tag (h k) a x)
        (record (ideal i c (spend p i) (intact (act (tag (h k) a x)) (tag (h k) a x)) x).1))
        (ideal i c (spend p i) (intact (act (tag (h k) a x)) (tag (h k) a x)) x).2 e xs) := by
  have cond := of_decide_eq_true go
  have live : held ⟨p,c⟩ i = true := by simp [held,hp]
  cases an : anomalous (h k) (tag (h k) a x) (act (tag (h k) a x)) x with
  | true => simp [flag]; split <;> omega
  | false =>
    have ha : maskOf p i = some (untag (h k) (tag (h k) a x) x) := by
      unfold untag tag; rw [xor_cancel_left]; exact hp
    have eq := actual_step (h k) (tag (h k) a x) (act (tag (h k) a x)) x ⟨p,c⟩ (wire cfg) i
      (Or.inl cond.2.1) (by simpa [wire] using cond.2.2.2) ha an
    simp only [fails,go,live,ite_true,hp,Option.getD_some,eq]
    simp [flag]

theorem exists_mask (p : Pool w) (j : Nat) (mem : j ∈ names p) : ∃ a, maskOf p j = some a := by
  induction p with
  | nil => simp at mem
  | cons q p ih =>
    obtain ⟨n,b⟩ := q
    by_cases eq : n = j
    · exact ⟨b,by simp [maskOf,eq]⟩
    · rw [maskOf,ite_eq_right eq]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem absent_mask (p : Pool w) (j : Nat) (no : j ∉ names p) : maskOf p j = none := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    obtain ⟨n,b⟩ := q
    have ne : n ≠ j := fun e => no (by simp [e])
    rw [maskOf,ite_eq_right ne]
    exact ih (fun m => no (List.mem_cons_of_mem _ m))

theorem once_left (bob extra : List Nat) (j : Nat) (one : (bob ++ extra).count j = 1)
    (mem : j ∈ bob) : bob.count j = 1 ∧ j ∉ extra := by
  rw [List.count_append] at one
  have pos := List.count_pos_iff.mpr mem
  refine ⟨by omega,fun m => ?_⟩
  have := List.count_pos_iff.mpr m
  omega

theorem once_right (bob extra : List Nat) (j : Nat) (one : (bob ++ extra).count j = 1)
    (no : j ∉ bob) : extra.count j = 1 := by
  rw [List.count_append,List.count_eq_zero.mpr no] at one
  omega

variable {keys : List K} {share : Nat} {hash : K → Hash d w}
    (xu : AuthRound.ExactXU keys hash share)

def tailE (Q : Plan d w m r) (c : Nat) (ex : List Nat) (k : K) (p : Pool w) :=
  mass (stocks w ex) (fun e => losses (hash k) cfg Q c p e)

include xu in
theorem send_frame (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (C : Nat) (go : sendable cfg c bob extra i = true) (live : i ∈ bob)
    (weak : ∀ u a ns, joint2 keys ns extra (fun k p e => losses (hash k) cfg (next u a)
      (count c) p e) ≤ C * (size w ns * size w extra)) :
    bad keys hash cfg (.send i act next) c bob extra ≤
      (price d w share keys.length * R d w ^ r + R d w * C) * (size w bob * size w extra) := by
  have cond := of_decide_eq_true go
  obtain ⟨once,notE⟩ := once_left bob extra i cond.2.2.1 live
  let Z := R d w ^ r * size w extra
  let T := fun (u : Pad w) (a : Entry d w) (k : K) (p : Pool w) =>
    mass (stocks w extra) (fun e => losses (hash k) cfg (next u a) (count c) p e)
  have point : ∀ k, mass (stocks w bob) (fun p => mass (stocks w extra) (fun e =>
      losses (hash k) cfg (.send i act next) c p e)) ≤
      mass (words (8*w)) (fun u => mass (stocks w (bob.erase i)) (fun p =>
        mass (words (Wd d w)) (Live.allowance u (act u) i c Z (T u) hash k p))) := by
    intro k
    let G := fun (a : Pad w) (p : Pool w) => mass (words (Wd d w)) fun x =>
      Live.allowance (tag (hash k) a x) (act (tag (hash k) a x)) i c Z (T (tag (hash k) a x))
        hash k p x
    let F := fun p => G ((maskOf p i).getD 0) (spend p i)
    have e := focus bob i once F G (by intro p _ a hp; simp [F,hp])
    refine Nat.le_trans (show _ ≤ mass (stocks w bob) F from ?_) ?_
    · apply Ticket.mass_mono_mem
      intro p mem
      have np : names p = bob := stock_names bob p mem
      obtain ⟨a,hp⟩ := exists_mask p i (by rw [np]; exact live)
      have bound : ∀ ee, ee ∈ stocks w extra → losses (hash k) cfg (.send i act next) c p ee ≤
          mass (words (Wd d w)) (fun x =>
            R d w ^ r * flag (anomalous (hash k) (tag (hash k) a x) (act (tag (hash k) a x)) x) +
            losses (hash k) cfg (next (tag (hash k) a x)
              (record (ideal i c (spend p i) (intact (act (tag (hash k) a x)) (tag (hash k) a x)) x).1))
              (count c) (ideal i c (spend p i) (intact (act (tag (hash k) a x)) (tag (hash k) a x)) x).2.masks ee) := by
        intro ee hee
        have ne : names ee = extra := stock_names extra ee hee
        have go' : sendable cfg c (names p) (names ee) i = true := by rw [np,ne]; exact go
        unfold losses
        rw [mass_tapes]
        apply mass_mono
        intro x
        have le := mass_mono (WC.tapes (words (Wd d w)) r) (send_point hash cfg i c act next k p ee go' a hp x)
        rw [mass_add,mass_const,WC.tapes_length,WC.words_length] at le
        apply Nat.le_trans le
        have st : (ideal i c (spend p i) (intact (act (tag (hash k) a x)) (tag (hash k) a x)) x).2 =
            ⟨(ideal i c (spend p i) (intact (act (tag (hash k) a x)) (tag (hash k) a x)) x).2.masks,
              count c⟩ := by
          unfold ideal; split <;> rfl
        rw [st]
        unfold R
        exact Nat.le_of_eq (by ac_rfl)
      apply Nat.le_trans (Ticket.mass_mono_mem _ bound)
      rw [mass_swap]
      simp only [F,G,hp,Option.getD_some]
      apply mass_mono
      intro x
      unfold Live.allowance T
      rw [mass_add,mass_const]
      simp only [Z,size]
      exact Nat.le_of_eq (by ac_rfl)
    · rw [e,mass_swap,mass_swap (words (8*w)) (stocks w (bob.erase i)) (fun u p =>
          mass (words (Wd d w)) (Live.allowance u (act u) i c Z (T u) hash k p))]
      apply Nat.le_of_eq
      apply mass_congr
      intro p
      unfold G
      rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w))
        (fun u x => Live.allowance u (act u) i c Z (T u) hash k p x)]
      apply mass_congr
      intro x
      exact xor_mass (hash k x) (fun u => Live.allowance u (act u) i c Z (T u) hash k p x)
  have le := mass_mono keys point
  rw [mass_swap keys (words (8*w))] at le
  apply Nat.le_trans le
  have lb := mass_mono (words (8*w)) (fun u =>
    Live.allowance_sum xu (bob.erase i) u (act u) i c Z (C * size w extra) (T u) (fun a ns => by
      have q := weak u a ns
      unfold joint2 at q
      change joint keys ns (T u a) ≤ _
      rw [show C * size w extra * size w ns = C * (size w ns * size w extra) by ac_rfl]
      exact q))
  rw [mass_const,WC.words_length] at lb
  apply Nat.le_trans lb
  rw [size_erase w i bob once]
  unfold N
  simp only [Z,Nat.add_mul,Nat.mul_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem once_le (bob extra : List Nat) (j : Nat) (one : (bob ++ extra).count j ≤ 1)
    (mem : j ∈ bob) : bob.count j = 1 ∧ j ∉ extra := by
  rw [List.count_append] at one
  have pos := List.count_pos_iff.mpr mem
  refine ⟨by omega,fun m => ?_⟩
  have := List.count_pos_iff.mpr m
  omega

/-- Sum over the sender's extra pool after spending one of its masks and uncovering the tag. -/
theorem hide_tag (k : K) (ex : List Nat) (once : ex.count i = 1)
    (L : Pad w → Pool w → Nat) (F : Pool w → Nat)
    (law : ∀ e, e ∈ stocks w ex → ∀ a, maskOf e i = some a →
      F e = mass (words (Wd d w)) (fun x => L (tag (hash k) a x) (spend e i))) :
    mass (stocks w ex) F =
      R d w * mass (words (8*w)) (fun u => mass (stocks w (ex.erase i)) (L u)) := by
  rw [focus ex i once F (fun a e => mass (words (Wd d w)) (fun x => L (tag (hash k) a x) e)) law]
  rw [mass_swap]
  have inner : ∀ e, mass (words (8*w)) (fun a => mass (words (Wd d w))
      (fun x => L (tag (hash k) a x) e)) = R d w * mass (words (8*w)) (fun u => L u e) := by
    intro e
    rw [mass_swap]
    have xm : ∀ x, mass (words (8*w)) (fun a => L (tag (hash k) a x) e) =
        mass (words (8*w)) (fun u => L u e) := fun x =>
      xor_mass (hash k x) (fun u => L u e)
    rw [mass_congr _ xm,mass_const,WC.words_length]
    rfl
  rw [mass_congr _ inner,mass_scale_left,mass_swap]

theorem quiet_frame (strict : cfg.strict = true) (act : Pad w → Action d w m)
    (next : Pad w → Entry d w → Plan d w m r) (C : Nat)
    (go : sendable cfg c bob extra i = true) (gone : i ∉ bob)
    (weak : ∀ u a ex, joint2 keys bob ex (fun k p e => losses (hash k) cfg (next u a)
      (count c) p e) ≤ C * (size w bob * size w ex)) :
    bad keys hash cfg (.send i act next) c bob extra ≤
      (price d w share keys.length * R d w ^ r + R d w * C) * (size w bob * size w extra) := by
  have cond := of_decide_eq_true go
  have once := once_right bob extra i cond.2.2.1 gone
  have point : ∀ k, ∀ p, p ∈ stocks w bob →
      mass (stocks w extra) (fun e => losses (hash k) cfg (.send i act next) c p e) =
      R d w * mass (words (8*w)) (fun u => mass (stocks w (extra.erase i))
        (fun e => losses (hash k) cfg (next u none) (count c) p e)) := by
    intro k p mem
    have np : names p = bob := stock_names bob p mem
    have dead : held ⟨p,c⟩ i = false := by
      simp [held,absent_mask p i (by simpa [names,np] using gone)]
    apply hide_tag i k extra once (fun u e => losses (hash k) cfg (next u none) (count c) p e)
    intro e he a ha
    have ne : names e = extra := stock_names extra e he
    have go' : sendable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
    unfold losses
    rw [mass_tapes]
    apply mass_congr
    intro x
    apply mass_congr
    intro xs
    rw [quiet_send hash cfg i c strict act next k p e go' dead x xs,ha]
    rfl
  have le : bad keys hash cfg (.send i act next) c bob extra ≤
      R d w * mass (words (8*w)) (fun u => joint2 keys bob (extra.erase i)
        (fun k p e => losses (hash k) cfg (next u none) (count c) p e)) := by
    unfold bad joint2 joint
    rw [mass_swap (words (8*w)) keys,← mass_scale_left]
    apply mass_mono
    intro k
    rw [mass_swap (words (8*w)) (stocks w bob),← mass_scale_left]
    apply Ticket.mass_mono_mem
    intro p mem
    exact Nat.le_of_eq (point k p mem)
  apply Nat.le_trans le
  have wb := mass_mono (words (8*w)) (fun u => weak u none (extra.erase i))
  rw [mass_const,WC.words_length] at wb
  apply Nat.le_trans (Nat.mul_le_mul_left _ wb)
  rw [size_erase w i extra once]
  unfold N
  rw [Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact Nat.le_of_eq (by ac_rfl)

include xu in
theorem probe_frame (t : Tuple d w m) (next : Entry d w → Plan d w m r) (C : Nat)
    (go : probable cfg c bob extra i = true) (live : i ∈ bob)
    (weak : ∀ a ns ex, joint2 keys ns ex (fun k p e => losses (hash k) cfg (next a)
      (count c) p e) ≤ C * (size w ns * size w ex)) :
    bad keys hash cfg (.probe i t next) c bob extra ≤
      (price d w share keys.length * R d w ^ r + R d w * C) * (size w bob * size w extra) := by
  have cond := of_decide_eq_true go
  obtain ⟨once,_⟩ := once_le bob extra i cond.2.2.1 live
  let L := fun (k : K) (p e : Pool w) => losses (hash k) cfg (next none) (count c) p e
  have point : ∀ k, mass (stocks w bob) (fun p => mass (stocks w extra) (fun e =>
      losses (hash k) cfg (.probe i t next) c p e)) ≤
      R d w ^ (r+1) * (size w (bob.erase i) * size w extra) +
      R d w * mass (stocks w (bob.erase i)) (fun p => mass (stocks w (i::extra)) (L k p)) := by
    intro k
    let G := fun (a : Pad w) (p : Pool w) => mass (stocks w extra) (fun e =>
      R d w * (R d w ^ r * flag (forged (hash k) a t) + L k p ((i,a)::e)))
    let F := fun p => G ((maskOf p i).getD 0) (spend p i)
    have e := focus bob i once F G (by intro p _ a hp; simp [F,hp])
    refine Nat.le_trans (show _ ≤ mass (stocks w bob) F from ?_) ?_
    · apply Ticket.mass_mono_mem
      intro p mem
      have np : names p = bob := stock_names bob p mem
      obtain ⟨a,hp⟩ := exists_mask p i (by rw [np]; exact live)
      simp only [F,G,hp,Option.getD_some]
      apply Ticket.mass_mono_mem
      intro ee hee
      have ne : names ee = extra := stock_names extra ee hee
      have go' : probable cfg c (names p) (names ee) i = true := by rw [np,ne]; exact go
      unfold losses
      rw [mass_tapes]
      have each : ∀ x, mass (WC.tapes (words (Wd d w)) r) (fun xs =>
          flag (fails (hash k) cfg (.probe i t next) ⟨p,c⟩ ee (.cons x xs))) ≤
          R d w ^ r * flag (forged (hash k) a t) + L k (spend p i) ((i,a)::ee) := by
        intro x
        have le := mass_mono (WC.tapes (words (Wd d w)) r)
          (live_probe hash cfg i c t next k p ee go' a hp x)
        rw [mass_add,mass_const,WC.tapes_length,WC.words_length] at le
        apply Nat.le_trans le
        unfold L losses R
        exact Nat.le_of_eq (by ac_rfl)
      apply Nat.le_trans (mass_mono _ each)
      rw [mass_const,WC.words_length]
      exact Nat.le_refl _
    · rw [e]
      simp only [G,Nat.mul_add,mass_add,mass_scale_left]
      apply Nat.add_le_add
      · have inner : ∀ a : Pad w, mass (stocks w (bob.erase i)) (fun _ =>
            mass (stocks w extra) (fun _ => flag (forged (hash k) a t))) =
            size w (bob.erase i) * size w extra * flag (forged (hash k) a t) := by
          intro a
          simp only [mass_const,size]
          ac_rfl
        rw [mass_congr _ inner,mass_scale_left,forge_once (hash k) t,Nat.mul_one,Nat.pow_succ]
        exact Nat.le_of_eq (by ac_rfl)
      · apply Nat.le_of_eq
        congr 1
        rw [mass_swap]
        apply mass_congr
        intro q
        rw [stock_sum]
  have le := mass_mono keys point
  rw [mass_add,mass_const,mass_scale_left] at le
  unfold bad joint2 joint
  apply Nat.le_trans le
  have wb := weak none (bob.erase i) (i::extra)
  unfold joint2 joint at wb
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R d w) wb) _)
  rw [size_erase w i bob once,size_cons]
  have same : keys.length = share * N w := xu.1
  rw [same]
  unfold price
  have h1 : share * N w * (R d w ^ (r + 1) * (size w (bob.erase i) * size w extra)) =
      R d w * share * R d w ^ r * (N w * size w (bob.erase i) * size w extra) := by
    rw [Nat.pow_succ]; ac_rfl
  have h2 : R d w * (C * (size w (bob.erase i) * (N w * size w extra))) =
      R d w * C * (N w * size w (bob.erase i) * size w extra) := by ac_rfl
  rw [h1,h2]
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_refl _)

theorem void_frame (strict : cfg.strict = true) (t : Tuple d w m)
    (next : Entry d w → Plan d w m r) (C : Nat)
    (go : probable cfg c bob extra i = true) (gone : i ∉ bob)
    (weak : joint2 keys bob extra (fun k p e => losses (hash k) cfg (next none)
      (count c) p e) ≤ C * (size w bob * size w extra)) :
    bad keys hash cfg (.probe i t next) c bob extra ≤
      (price d w share keys.length * R d w ^ r + R d w * C) * (size w bob * size w extra) := by
  have le : bad keys hash cfg (.probe i t next) c bob extra ≤
      R d w * joint2 keys bob extra (fun k p e => losses (hash k) cfg (next none) (count c) p e) := by
    unfold bad joint2 joint
    rw [← mass_scale_left]
    apply mass_mono
    intro k
    rw [← mass_scale_left]
    apply Ticket.mass_mono_mem
    intro p mem
    rw [← mass_scale_left]
    apply Ticket.mass_mono_mem
    intro ee hee
    have np : names p = bob := stock_names bob p mem
    have ne : names ee = extra := stock_names extra ee hee
    have go' : probable cfg c (names p) (names ee) i = true := by rw [np,ne]; exact go
    have dead : held ⟨p,c⟩ i = false := by
      simp [held,absent_mask p i (by simpa [names,np] using gone)]
    unfold losses
    dsimp only
    rw [mass_tapes]
    simp only [quiet_probe hash cfg i c strict t next k p ee go' dead]
    rw [mass_const,WC.words_length]
    exact Nat.le_refl _
  apply Nat.le_trans le
  apply Nat.le_trans (Nat.mul_le_mul_left _ weak)
  simp only [Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  exact Nat.le_of_eq (by ac_rfl)

theorem charge_cancel (cfg : Config) (c r len share : Nat) :
    R d w * (Post.charge d w share len r (Post.budget (wire cfg) c r) / R d w) =
      Post.charge d w share len r (Post.budget (wire cfg) c r) := by
  apply Nat.mul_div_cancel'
  unfold Post.charge
  cases r with
  | zero =>
    cases e : cfg.limit <;> simp [Post.budget,wire,e]
  | succ r =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.dvd_mul_left _ _

include xu in
/-- **Receiver and probe discrepancies.** Strict counting, any finite plan, both pools.
The bound charges one unit of the receiver budget per step, whether the step is a check,
a probe or a `noMask` answer. -/
theorem frame (strict : cfg.strict = true) (P : Plan d w m r) (c : Nat) (bob extra : List Nat) :
    R d w * bad keys hash cfg P c bob extra ≤
      Post.charge d w share keys.length r (Post.budget (wire cfg) c r) *
        (size w bob * size w extra) := by
  induction P generalizing c bob extra with
  | done =>
    simp [bad,joint2,joint,losses,mass_tapes_zero,fails,flag,mass_const]
  | @send r i act next ih =>
    cases go : sendable cfg c bob extra i with
    | false =>
      rw [show bad keys hash cfg (.send i act next) c bob extra = 0 from zero_joint _ _ _ _
        (fun k p e hp he => by
          simp [losses,mass_tapes,fails,stock_names _ _ hp,stock_names _ _ he,names,go,flag,
            mass_const])]
      exact Nat.zero_le _
    | true =>
      have weak : ∀ u a ns ex, joint2 keys ns ex (fun k p e => losses (hash k) cfg (next u a)
          (count c) p e) ≤ (Post.charge d w share keys.length r (Post.budget (wire cfg) (count c) r) / R d w) * (size w ns * size w ex) := by
        intro u a ns ex
        apply Nat.le_of_mul_le_mul_left _ (show 0 < R d w from Nat.pow_pos (by decide))
        rw [← Nat.mul_assoc,charge_cancel cfg (count c) r keys.length share]
        exact ih u a (count c) ns ex
      have b : bad keys hash cfg (.send i act next) c bob extra ≤
          (price d w share keys.length * R d w ^ r + R d w * (Post.charge d w share keys.length r (Post.budget (wire cfg) (count c) r) / R d w)) *
            (size w bob * size w extra) := by
        by_cases live : i ∈ bob
        · exact send_frame cfg i c bob extra xu act next _ go live
            (fun u a ns => weak u a ns extra)
        · exact quiet_frame cfg i c bob extra strict act next _ go live
            (fun u a ex => weak u a bob ex)
      apply Nat.le_trans (Nat.mul_le_mul_left _ b)
      have cc := charge_cancel (d := d) (w := w) cfg (count c) r keys.length share
      rw [Nat.add_mul,Nat.mul_add,cc,budget_step cfg c r (of_decide_eq_true go).2.2.2]
      unfold Post.charge
      rw [Nat.pow_succ]
      simp only [Nat.add_mul,Nat.one_mul]
      exact Nat.le_of_eq (by ac_rfl)
  | @probe r i t next ih =>
    cases go : probable cfg c bob extra i with
    | false =>
      rw [show bad keys hash cfg (.probe i t next) c bob extra = 0 from zero_joint _ _ _ _
        (fun k p e hp he => by
          simp [losses,mass_tapes,fails,stock_names _ _ hp,stock_names _ _ he,names,go,flag,
            mass_const])]
      exact Nat.zero_le _
    | true =>
      have weak : ∀ a ns ex, joint2 keys ns ex (fun k p e => losses (hash k) cfg (next a)
          (count c) p e) ≤ (Post.charge d w share keys.length r (Post.budget (wire cfg) (count c) r) / R d w) * (size w ns * size w ex) := by
        intro a ns ex
        apply Nat.le_of_mul_le_mul_left _ (show 0 < R d w from Nat.pow_pos (by decide))
        rw [← Nat.mul_assoc,charge_cancel cfg (count c) r keys.length share]
        exact ih a (count c) ns ex
      have b : bad keys hash cfg (.probe i t next) c bob extra ≤
          (price d w share keys.length * R d w ^ r + R d w * (Post.charge d w share keys.length r (Post.budget (wire cfg) (count c) r) / R d w)) *
            (size w bob * size w extra) := by
        by_cases live : i ∈ bob
        · exact probe_frame cfg i c bob extra xu t next _ go live weak
        · exact void_frame cfg i c bob extra strict t next _ go live (weak none bob extra)
      apply Nat.le_trans (Nat.mul_le_mul_left _ b)
      have cc := charge_cancel (d := d) (w := w) cfg (count c) r keys.length share
      rw [Nat.add_mul,Nat.mul_add,cc,budget_step cfg c r (of_decide_eq_true go).2.2.2]
      unfold Post.charge
      rw [Nat.pow_succ]
      simp only [Nat.add_mul,Nat.one_mul]
      exact Nat.le_of_eq (by ac_rfl)

/-! ## Retrospective candidates -/

def tests (P : Plan d w m r) (c : Nat) (g : Post.Rule d w) (k : K) (p e : Pool w) :=
  mass (WC.tapes (words (Wd d w)) r) fun xs => N w * flag (lucky (h k) cfg P ⟨p,c⟩ e xs g)

def cost (ks : List K) (P : Plan d w m r) (c : Nat) (bob extra : List Nat) (g : Post.Rule d w) :=
  joint2 ks bob extra (tests h cfg P c g)

def total2 (ks : List K) (bob extra : List Nat) (n : Nat) :=
  ks.length * (size w bob * size w extra) * R d w ^ n

/-- Spend a pool mask, reveal its masked tag, keep the word. -/
theorem hide_both (k : K) (ex : List Nat) (once : ex.count i = 1)
    (M : Pad w → Raw d w → Pool w → Nat) (F : Pool w → Nat)
    (law : ∀ e, e ∈ stocks w ex → ∀ a, maskOf e i = some a →
      F e = mass (words (Wd d w)) (fun x => M (tag (h k) a x) x (spend e i))) :
    mass (stocks w ex) F =
      mass (words (8*w)) (fun u => mass (stocks w (ex.erase i)) (fun e =>
        mass (words (Wd d w)) (fun x => M u x e))) := by
  rw [focus ex i once F (fun a e => mass (words (Wd d w)) (fun x => M (tag (h k) a x) x e)) law]
  rw [mass_swap]
  have inner : ∀ e, mass (words (8*w)) (fun a => mass (words (Wd d w))
      (fun x => M (tag (h k) a x) x e)) =
      mass (words (8*w)) (fun u => mass (words (Wd d w)) (fun x => M u x e)) := by
    intro e
    rw [mass_swap,mass_swap (words (8*w)) (words (Wd d w)) (fun u x => M u x e)]
    apply mass_congr
    intro x
    exact xor_mass (h k x) (fun u => M u x e)
  rw [mass_congr _ inner,mass_swap]

/-- One retrospective candidate against a word that is absent from the suffix. -/
theorem miss_once (g : Post.Rule d w) (u : Pad w) (rest : Tape (Raw d w) r → Book d w)
    (more : Tape (Raw d w) r → Bool) :
    mass (words (Wd d w)) (fun x => mass (WC.tapes (words (Wd d w)) r) (fun xs =>
      N w * flag (Post.strike g u none x (rest xs) || more xs))) ≤
    R d w ^ (r+1) + R d w * mass (WC.tapes (words (Wd d w)) r) (fun xs => N w * flag (more xs)) := by
  rw [mass_swap]
  rw [show R d w ^ (r+1) = mass (WC.tapes (words (Wd d w)) r) (fun _ => R d w) by
    rw [mass_const,WC.tapes_length,WC.words_length,Nat.pow_succ]; rfl]
  rw [← mass_scale_left,← mass_add]
  apply mass_mono
  intro xs
  have step (x : Raw d w) :
      N w * flag (Post.strike g u none x (rest xs) || more xs) ≤
        N w * flag (Post.strike g u none x (rest xs)) + N w * flag (more xs) := by
    cases Post.strike g u none x (rest xs) <;> cases more xs <;> simp [flag]
  have le := mass_mono (words (Wd d w)) step
  rw [mass_add,mass_const,WC.words_length] at le
  exact Nat.le_trans le (Nat.add_le_add_right (Post.one_late g u (rest xs)) _)

theorem mass_congr_mem {X : Type} (xs : List X) {f g : X → Nat}
    (hfg : ∀ x, x ∈ xs → f x = g x) : mass xs f = mass xs g :=
  Nat.le_antisymm (Ticket.mass_mono_mem xs (fun x hx => Nat.le_of_eq (hfg x hx)))
    (Ticket.mass_mono_mem xs (fun x hx => Nat.le_of_eq (hfg x hx).symm))

def trial (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (g : Post.Rule d w) (u : Pad w) (k : K) (p e : Pool w) (x : Raw d w) :=
  let out := ideal i c p (intact (act u) u) x
  let a := record out.1
  mass (WC.tapes (words (Wd d w)) r) fun xs =>
    N w * flag (Post.strike g u a x (transcript (h k) cfg (next u a) out.2 e xs).1 ||
      lucky (h k) cfg (next u a) out.2 e xs (Post.later g u a))

variable (ks : List K)

theorem send_late (act : Pad w → Action d w m) (next : Pad w → Entry d w → Plan d w m r)
    (g : Post.Rule d w) (u : Pad w) (ns : List Nat) (q : Nat)
    (ih : ∀ a ls ex f, cost h cfg ks (next u a) (count c) ls ex f ≤ q * total2 (d := d) (w := w) ks ls ex r) :
    joint2 ks ns extra (fun k p e => mass (words (Wd d w)) (trial h cfg i c act next g u k p e)) ≤
      (q+1) * total2 (d := d) (w := w) ks ns extra (r+1) := by
  cases keep : intact (act u) u with
  | false =>
    have point : ∀ k p e, mass (words (Wd d w)) (trial h cfg i c act next g u k p e) ≤
        R d w ^ (r+1) + R d w * tests h cfg (next u none) (count c) (Post.later g u none) k p e := by
      intro k p e
      unfold trial tests
      simp only [keep,ideal,Bool.false_eq_true,ite_false,record]
      exact miss_once g u _ _
    have le : joint2 ks ns extra (fun k p e => mass (words (Wd d w)) (trial h cfg i c act next g u k p e)) ≤
        joint2 ks ns extra (fun _ (_ : Pool w) (_ : Pool w) => R d w ^ (r+1)) +
          R d w * cost h cfg ks (next u none) (count c) ns extra (Post.later g u none) := by
      unfold cost joint2 joint
      dsimp only
      rw [← mass_scale_left,← mass_add]
      apply mass_mono; intro k
      rw [← mass_scale_left,← mass_add]
      apply mass_mono; intro p
      rw [← mass_scale_left,← mass_add]
      apply mass_mono; intro e
      exact point k p e
    apply Nat.le_trans le
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih none ns extra _)) _)
    simp only [joint2,joint,mass_const,total2,size]
    rw [Nat.pow_succ]
    simp only [Nat.add_mul,Nat.one_mul]
    exact Nat.le_of_eq (by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]; exact Nat.add_comm _ _)
  | true =>
    let T := fun (a : Entry d w) (k : K) (p : Pool w) =>
      mass (stocks w extra) (fun e => tests h cfg (next u a) (count c) (Post.later g u a) k p e)
    have eq : joint2 ks ns extra (fun k p e => mass (words (Wd d w)) (trial h cfg i c act next g u k p e)) =
        mass (words ((8*d+8*w)+8*w)) (fun o => joint ks (2*i::(2*i+1)::ns)
          (T (some (ackOf i o,Data.chunkOf o)))) := by
      rw [← Ledger.renewal_identity ks ns i c T]
      unfold joint2 joint
      apply mass_congr; intro k
      apply mass_congr; intro p
      rw [mass_swap]
      apply mass_congr; intro e
      unfold trial tests
      apply mass_congr; intro x
      simp only [keep,ideal,ite_true,record,Post.strike,Option.isNone_some,
        Bool.false_and,Bool.false_or]
    rw [eq]
    have le := mass_mono (words ((8*d+8*w)+8*w)) (fun o =>
      ih (some (ackOf (d := d) (w := w) i o,Data.chunkOf o)) (2*i::(2*i+1)::ns) extra
        (Post.later g u (some (ackOf i o,Data.chunkOf o))))
    rw [mass_const,WC.words_length] at le
    apply Nat.le_trans le
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    unfold total2
    rw [size_cons,size_cons,Nat.pow_succ,split_size]
    unfold O
    exact Nat.le_of_eq (by ac_rfl)

theorem total_step (ns extra : List Nat) (j : Nat) (once : ns.count j = 1) (n : Nat) :
    N w * total2 (d := d) (w := w) ks (ns.erase j) extra n = total2 (d := d) (w := w) ks ns extra n := by
  unfold total2
  rw [size_erase w j ns once]
  ac_rfl

/-- **Retrospective guesses.** Any rule may pick, after the whole reference book, one candidate
for every sending slot that the reference refused or left unanswered. -/
theorem late (P : Plan d w m r) (c : Nat) (bob extra : List Nat)
    (g : Post.Rule d w) :
    cost h cfg ks P c bob extra g ≤
      Post.budget (wire cfg) c r * total2 (d := d) (w := w) ks bob extra r := by
  induction P generalizing c bob extra g with
  | done =>
    unfold cost joint2 joint tests
    simp [mass_tapes_zero,lucky,flag,mass_const]
  | @send r i act next ih =>
    cases go : sendable cfg c bob extra i with
    | false =>
      rw [show cost h cfg ks (.send i act next) c bob extra g = 0 from zero_joint _ _ _ _
        (fun k p e hp he => by
          simp [tests,mass_tapes,lucky,stock_names _ _ hp,stock_names _ _ he,names,go,flag,
            mass_const])]
      exact Nat.zero_le _
    | true =>
      have cond := of_decide_eq_true go
      rw [budget_step cfg c r cond.2.2.2]
      by_cases live : i ∈ bob
      · obtain ⟨once,_⟩ := once_left bob extra i cond.2.2.1 live
        have point : ∀ k, mass (stocks w bob) (fun p => mass (stocks w extra)
            (tests h cfg (.send i act next) c g k p)) =
            mass (words (8*w)) (fun u => mass (stocks w (bob.erase i)) (fun p =>
              mass (stocks w extra) (fun e =>
                mass (words (Wd d w)) (trial h cfg i c act next g u k p e)))) := by
          intro k
          rw [hide_both h i k bob once (fun u x p => mass (stocks w extra) (fun e =>
              trial h cfg i c act next g u k p e x)) _ (by
            intro p hp a ha
            rw [mass_swap]
            apply mass_congr_mem
            intro e he
            have np : names p = bob := stock_names bob p hp
            have ne : names e = extra := stock_names extra e he
            have go' : sendable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
            have hl : held ⟨p,c⟩ i = true := by simp [held,ha]
            unfold tests
            rw [mass_tapes]
            apply mass_congr; intro x
            unfold trial
            apply mass_congr; intro xs
            simp only [lucky,go',hl,ite_true,ha,Option.getD_some])]
          apply mass_congr; intro u
          apply mass_congr; intro p
          exact mass_swap _ _ _
        have le : cost h cfg ks (.send i act next) c bob extra g ≤
            mass (words (8*w)) (fun u => joint2 ks (bob.erase i) extra (fun k p e =>
              mass (words (Wd d w)) (trial h cfg i c act next g u k p e))) := by
          unfold cost joint2 joint
          rw [mass_swap (words (8*w)) ks]
          apply Nat.le_of_eq
          apply mass_congr; intro k
          rw [point k,mass_swap]
        apply Nat.le_trans le
        have lb := mass_mono (words (8*w)) (fun u =>
          send_late h cfg i c extra ks act next g u (bob.erase i) _
            (fun a ls ex f => ih u a (count c) ls ex f))
        rw [mass_const,WC.words_length] at lb
        apply Nat.le_trans lb
        rw [← total_step ks bob extra i once (r+1)]
        unfold N
        exact Nat.le_of_eq (by ac_rfl)
      · have once := once_right bob extra i cond.2.2.1 live
        have point : ∀ k p, p ∈ stocks w bob → mass (stocks w extra)
            (tests h cfg (.send i act next) c g k p) ≤
            mass (words (8*w)) (fun u => mass (stocks w (extra.erase i)) (fun e =>
              R d w ^ (r+1) + R d w * tests h cfg (next u none) (count c) (Post.later g u none) k p e)) := by
          intro k p hp
          have np : names p = bob := stock_names bob p hp
          have dead : held ⟨p,c⟩ i = false := by
            simp [held,absent_mask p i (by simpa [names,np] using live)]
          rw [hide_both h i k extra once (fun u x e => mass (WC.tapes (words (Wd d w)) r) (fun xs =>
              N w * flag (Post.strike g u none x (transcript (h k) cfg (next u none) ⟨p,count c⟩ e xs).1 ||
                lucky (h k) cfg (next u none) ⟨p,count c⟩ e xs (Post.later g u none)))) _ (by
            intro e he a ha
            have ne : names e = extra := stock_names extra e he
            have go' : sendable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
            unfold tests
            rw [mass_tapes]
            apply mass_congr; intro x
            apply mass_congr; intro xs
            simp only [lucky,go',dead,ite_true,Bool.false_eq_true,ite_false,ha,Option.getD_some,stall])]
          apply mass_mono; intro u
          apply mass_mono; intro e
          exact miss_once g u _ _
        have le : cost h cfg ks (.send i act next) c bob extra g ≤
            mass (words (8*w)) (fun u => joint2 ks bob (extra.erase i) (fun _ (_ : Pool w) (_ : Pool w) => R d w ^ (r+1)) +
              R d w * cost h cfg ks (next u none) (count c) bob (extra.erase i) (Post.later g u none)) := by
          have step1 : cost h cfg ks (.send i act next) c bob extra g ≤
              mass ks (fun k => mass (stocks w bob) (fun p => mass (words (8*w)) (fun u =>
                mass (stocks w (extra.erase i)) (fun e =>
                  R d w ^ (r+1) + R d w * tests h cfg (next u none) (count c) (Post.later g u none) k p e)))) := by
            unfold cost joint2 joint
            apply mass_mono; intro k
            apply Ticket.mass_mono_mem; intro p hp
            exact point k p hp
          apply Nat.le_trans step1
          apply Nat.le_of_eq
          simp only [mass_swap (stocks w bob) (words (8*w))]
          rw [mass_swap ks (words (8*w))]
          apply mass_congr; intro u
          unfold cost joint2 joint
          simp only [mass_add,mass_scale_left]
        apply Nat.le_trans le
        have lb : mass (words (8*w)) (fun u =>
              joint2 ks bob (extra.erase i) (fun _ (_ : Pool w) (_ : Pool w) => R d w ^ (r+1)) +
              R d w * cost h cfg ks (next u none) (count c) bob (extra.erase i) (Post.later g u none)) ≤
            mass (words (8*w)) (fun _ =>
              joint2 ks bob (extra.erase i) (fun _ (_ : Pool w) (_ : Pool w) => R d w ^ (r+1)) +
              R d w * (Post.budget (wire cfg) (count c) r *
                total2 (d := d) (w := w) ks bob (extra.erase i) r)) :=
          mass_mono _ (fun u => Nat.add_le_add_left (Nat.mul_le_mul_left (R d w)
            (ih u none (count c) bob (extra.erase i) (Post.later g u none))) _)
        rw [mass_const,WC.words_length] at lb
        apply Nat.le_trans lb
        have te : total2 (d := d) (w := w) ks bob extra (r+1) =
            N w * total2 (d := d) (w := w) ks bob (extra.erase i) (r+1) := by
          unfold total2; rw [size_erase w i extra once]; ac_rfl
        rw [te]
        simp only [joint2,joint,mass_const,total2,size]
        unfold N
        rw [Nat.pow_succ]
        exact Nat.le_of_eq (by
          simp only [Nat.mul_add,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          exact Nat.add_comm _ _)
  | @probe r i t next ih =>
    cases go : probable cfg c bob extra i with
    | false =>
      rw [show cost h cfg ks (.probe i t next) c bob extra g = 0 from zero_joint _ _ _ _
        (fun k p e hp he => by
          simp [tests,mass_tapes,lucky,stock_names _ _ hp,stock_names _ _ he,names,go,flag,
            mass_const])]
      exact Nat.zero_le _
    | true =>
      have cond := of_decide_eq_true go
      rw [budget_step cfg c r cond.2.2.2]
      have up : Post.budget (wire cfg) (count c) r * total2 (d := d) (w := w) ks bob extra (r+1) ≤
          (Post.budget (wire cfg) (count c) r + 1) * total2 (d := d) (w := w) ks bob extra (r+1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      apply Nat.le_trans _ up
      by_cases live : i ∈ bob
      · obtain ⟨once,_⟩ := once_le bob extra i cond.2.2.1 live
        have point : ∀ k, mass (stocks w bob) (fun p => mass (stocks w extra)
            (tests h cfg (.probe i t next) c g k p)) =
            R d w * mass (stocks w (bob.erase i)) (fun p => mass (stocks w (i::extra))
              (tests h cfg (next none) (count c) (Post.later g 0 none) k p)) := by
          intro k
          rw [focus bob i once _ (fun a p => mass (stocks w extra) (fun e =>
              R d w * tests h cfg (next none) (count c) (Post.later g 0 none) k p ((i,a)::e))) (by
            intro p hp a ha
            apply mass_congr_mem
            intro e he
            have np : names p = bob := stock_names bob p hp
            have ne : names e = extra := stock_names extra e he
            have go' : probable cfg c (names p) (names e) i = true := by rw [np,ne]; exact go
            have hl : held ⟨p,c⟩ i = true := by simp [held,ha]
            unfold tests
            rw [mass_tapes]
            simp only [lucky,go',hl,ite_true,ha,Option.getD_some]
            rw [mass_const,WC.words_length]
            rfl)]
          rw [mass_swap,← mass_scale_left]
          apply mass_congr; intro p
          rw [stock_sum,← mass_scale_left]
          apply mass_congr; intro a
          rw [mass_scale_left]
        have le : cost h cfg ks (.probe i t next) c bob extra g =
            R d w * cost h cfg ks (next none) (count c) (bob.erase i) (i::extra) (Post.later g 0 none) := by
          unfold cost joint2 joint
          rw [← mass_scale_left]
          apply mass_congr; intro k
          exact point k
        rw [le]
        apply Nat.le_trans (Nat.mul_le_mul_left _ (ih none (count c) (bob.erase i) (i::extra) _))
        unfold total2
        rw [size_erase w i bob once,size_cons,Nat.pow_succ]
        exact Nat.le_of_eq (by ac_rfl)
      · have le : cost h cfg ks (.probe i t next) c bob extra g =
            R d w * cost h cfg ks (next none) (count c) bob extra (Post.later g 0 none) := by
          unfold cost joint2 joint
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
            simp [held,absent_mask p i (by simpa [names,np] using live)]
          unfold tests
          rw [mass_tapes]
          simp only [lucky,go',dead,ite_true,Bool.false_eq_true,ite_false,stall]
          rw [mass_const,WC.words_length]
          rfl
        rw [le]
        apply Nat.le_trans (Nat.mul_le_mul_left _ (ih none (count c) bob extra _))
        unfold total2
        rw [Nat.pow_succ]
        exact Nat.le_of_eq (by ac_rfl)

/-! ## Combined event and the profile 6 bound -/

/-- A discrepancy of the actual receiver, an accepted probe, or a successful retrospective
candidate for a refused or unanswered sending slot. -/
def fault (H : Hash d w) (cfg : Config) (P : Plan d w m r) (s : State w) (e : Pool w)
    (xs : Tape (Raw d w) r) (g : Post.Rule d w) :=
  fails H cfg P s e xs || lucky H cfg P s e xs g

def tally (P : Plan d w m r) (c : Nat) (bob extra : List Nat) (g : Post.Rule d w) :=
  joint2 ks bob extra fun k p e => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (fault (h k) cfg P ⟨p,c⟩ e xs g)

theorem late_cap (P : Plan d w m r) (c : Nat) (bob extra : List Nat) (g : Post.Rule d w) :
    N w * tally h cfg ks P c bob extra g ≤
      N w * bad ks h cfg P c bob extra +
        Post.budget (wire cfg) c r * total2 (d := d) (w := w) ks bob extra r := by
  apply Nat.le_trans _ (Nat.add_le_add_left (late h cfg ks P c bob extra g) _)
  unfold tally bad cost tests losses joint2 joint
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono; intro k
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono; intro p
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono; intro e
  rw [← mass_scale_left,← mass_scale_left,← mass_add]
  apply mass_mono; intro xs
  unfold fault
  cases fails (h k) cfg P ⟨p,c⟩ e xs <;> cases lucky (h k) cfg P ⟨p,c⟩ e xs g <;> simp [flag]

include xu in
/-- **The bound of the continued game.** With `q` the remaining receiver budget,
the event has probability at most `2q/N + q/R`. -/
theorem onward_limit (strict : cfg.strict = true) (P : Plan d w m r) (c : Nat)
    (bob extra : List Nat) (g : Post.Rule d w) :
    N w * R d w * tally hash cfg keys P c bob extra g ≤
      (2 * Post.budget (wire cfg) c r * R d w + Post.budget (wire cfg) c r * N w) *
        total2 (d := d) (w := w) keys bob extra r := by
  apply Post.fee_add _ _ _ _ _ _ (late_cap hash cfg keys P c bob extra g)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (frame cfg xu strict P c bob extra))
  apply Nat.le_of_eq
  unfold Post.charge price total2
  have same : keys.length = share * N w := xu.1
  rw [same]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- Profile 6: two routes, 128-bit fields, the Toeplitz round hash on 8831 key bits.
From the eight roots with an empty sender pool. -/
theorem wide_onward (strict : cfg.strict = true) (P : Plan 1024 16 m r) (c : Nat)
    (g : Post.Rule 1024 16) :
    N 16 * R 1024 16 * tally Post.wideHash cfg (byteKeys 1104) P c Octet.up [] g ≤
      (2 * Post.budget (wire cfg) c r * R 1024 16 + Post.budget (wire cfg) c r * N 16) *
        total2 (d := 1024) (w := 16) (byteKeys 1104) Octet.up [] r :=
  onward_limit cfg Post.wide_xu strict P c Octet.up [] g

end Retry.Renewal.Onward
