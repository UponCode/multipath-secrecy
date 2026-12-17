import Frontier

set_option autoImplicit false

namespace Retry.Renewal.Returns
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open AuthRound (Edit)
open KeyGrowth (joinKey)

variable {d w m : Nat} {K : Type}

abbrev Cache (d w : Nat) := Buffer (Body d w)
abbrev Packets := List (Nat × Bytes)

/-- Scan arbitrary public bytes, requiring that no name completes yet. -/
def prepare (label : Bytes) : Cache d w → Packets → Option (Cache d w)
  | b, [] => some b
  | b, a::rest =>
    match (parseEnvelope d w 2 label a).frame? with
    | none => prepare label b rest
    | some f =>
      let more := offer 3 f b
      match complete 3 more f.name with
      | none => prepare label more rest
      | some _ => none

theorem prepare_sound (H : Hash d w) (cfg : Config) (label : Bytes)
    (s : State w) (b p : Cache d w) (xs ys : Packets) (ok : prepare label b xs = some p) :
    window 2 H cfg label b s (xs ++ ys) =
      let z := window 2 H cfg label p s ys
      { z with used := z.used + xs.length } := by
  induction xs generalizing b with
  | nil =>
    simp only [prepare,Option.some.injEq] at ok
    subst b; rfl
  | cons a xs ih =>
    rw [List.cons_append]
    cases e : (parseEnvelope d w 2 label a).frame? with
    | none =>
      rw [window_skip _ e,ih b (by simpa only [prepare,e] using ok)]
      rfl
    | some f =>
      cases q : complete 3 (offer 3 f b) f.name with
      | some t => simp only [prepare,e,q] at ok; contradiction
      | none =>
        rw [window_more _ e q,ih _ (by simpa only [prepare,e,q] using ok)]
        rfl

theorem drop_offer (n : Nat) (f : Frames.Frame (Body d w)) (b : Cache d w) :
    drop (offer n f b) f.name = drop b f.name := by
  induction b with
  | nil => simp [offer,drop]
  | cons z b ih =>
    obtain ⟨i,l⟩ := z
    by_cases e : i = f.name <;> simp [offer,drop,e,ih]

inductive Hole where | left | mid | right

def port : Hole → Nat
  | .left => 0
  | .mid => 1
  | .right => 2

def waiting (a b : Body d w) : Hole → Slots (Body d w)
  | .left => [none,some a,some b]
  | .mid => [some a,none,some b]
  | .right => [some a,some b,none]

def insertLast (a b y : Body d w) : Hole → Tuple d w 2
  | .left => .cons y (.cons a (.cons b .nil))
  | .mid => .cons a (.cons y (.cons b .nil))
  | .right => .cons a (.cons b (.cons y .nil))

/-- The last value is the unread share with its known XOR offset folded
into the shift, or a public replacement. Any of the three ports can be last. -/
structure Finish (d w : Nat) where
  hole : Hole
  a : Body d w
  b : Body d w
  edit : Edit (Wd d w)
  auth : Pad w
  back : Option Bytes → Option (Pad w)

def offset (v : Raw d w) : Edit (Wd d w) → Edit (Wd d w)
  | .shift z => .shift (z ^^^ v)
  | .overwrite z => .overwrite (z ^^^ v)

open Multipath (combine)

def turn (e : Finish d w) : Turn d w 2 where
  back := e.back
  action := {
    edit := offset (e.a.1 ^^^ e.b.1) e.edit
    claimed := e.auth ^^^ (e.a.2 ^^^ e.b.2)
    body := fun x => insertLast e.a e.b (e.edit.apply x,e.auth) e.hole
    value_eq := by
      intro x
      cases e.hole <;> cases e.edit <;>
        simp only [insertLast,combine,firsts,offset,Edit.apply] <;> ac_rfl
    tag_eq := by
      intro x
      cases e.hole <;>
        simp only [insertLast,combine,seconds] <;> ac_rfl }

structure Batch (d w : Nat) (label : Bytes) (start : Cache d w) (i : Nat) where
  bytes : Packets
  pending : Cache d w
  last : Finish d w
  scan : prepare label start bytes = some pending
  ready : slotsOf pending i = some (waiting last.a last.b last.hole)

variable {label : Bytes} {start : Cache d w} {i : Nat}

def packet (i : Nat) (e : Finish d w) (x : Raw d w) : Frames.Frame (Body d w) :=
  ⟨i,port e.hole,(e.edit.apply x,e.auth)⟩

def feed (g : Batch d w label start i) (x : Raw d w) : Packets :=
  let f := packet i g.last x
  g.bytes ++ [(f.route,encodeEnvelope d w label f)]

def remaining (g : Batch d w label start i) := drop g.pending i

theorem last_complete (g : Batch d w label start i) (x : Raw d w) :
    complete 3 (offer 3 (packet i g.last x) g.pending) i =
      some ((turn g.last).action.body x) := by
  rw [complete,slotsOf_offer]
  simp only [packet,ite_true,g.ready,Option.getD_some,turn]
  cases g.last.hole <;> rfl

theorem batch_exact (H : Hash d w) (cfg : Config) (s : State w)
    (g : Batch d w label start i) (x : Raw d w)
    (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2^31) :
    window 2 H cfg label start s (feed g x) =
      let ds := execute H (wire cfg) s i ((turn g.last).action.body x)
      ⟨.complete i ds.1,(feed g x).length,remaining g,ds.2⟩ := by
  let f := packet i g.last x
  have hr : f.route < 3 := by
    change port g.last.hole < 3
    cases g.last.hole <;> decide
  have hf : (parseEnvelope d w 2 label (f.route,encodeEnvelope d w label f)).frame? = some f := by
    rw [parse_encode label f hl lo (show i < 2^32 by omega) hr (by omega)]; rfl
  unfold feed
  rw [prepare_sound H cfg label s _ _ _ _ g.scan]
  rw [window_full [] hf (last_complete g x),drop_offer]
  simp only [execute,hi,ite_true,List.length_append,List.length_cons,List.length_nil]
  rw [Nat.add_comm 1]
  rfl

/-- The next batch must start in the actual surviving public cache.
No bit of the hidden word is available to the scheduler except via the reply. -/
inductive Flow (d w : Nat) (label : Bytes) : Cache d w → Nat → Type where
  | done {b : Cache d w} (guess : Option (Nat × Pad w)) : Flow d w label b 0
  | step {b : Cache d w} {r : Nat} (i : Nat) (g : Pad w → Batch d w label b i)
      (next : ∀ u : Pad w, Option Bytes → Flow d w label (remaining (g u)) r) :
      Flow d w label b (r+1)

def plan : {b : Cache d w} → {r : Nat} → Flow d w label b r → List Nat → Tree d w 2 r
  | _, _, .done guess, _ => .done guess
  | _, _, .step i g next, ns => .step (if i ∈ ns then i else 0) (fun u => turn (g u).last)
      (fun u ack => plan (next u ack) (change ns i (echo i (turn (g u).last) ack)))

/-- A runtime monitor. Computing tags uses Alice's own pool.
A closed or unavailable sender request stops without sending.
Every executed step compares the byte receiver's entire output with
the ideal decision and successor state, checks for false issuance, and
checks every remaining Alice lookup against Bob's actual pool. -/
def agrees (a b : Pool w) := (names a).all (fun j =>
  decide (j ∈ names b ∧ maskOf a j = maskOf b j))

theorem agrees_iff (a b : Pool w) : agrees a b = true ↔ Covered a b := by
  simp [agrees,List.all_eq_true,Covered]

def monitor (H : Hash d w) (cfg : Config) (probe : Bool) :
    {b : Cache d w} → {r : Nat} → Flow d w label b r → Cache d w →
      Pool w → State w → Tape (Raw d w) r → Bool
  | _, _, .done guess, _, _, s, .nil => hit probe s.masks guess
  | _, _, .step i g next, buf, a, s, .cons x xs =>
    if valid (wire cfg) s.checks (names a) i then
      let u := tag H ((maskOf a i).getD 0) x
      let t := turn (g u).last
      let z := window 2 H cfg label buf s (feed (g u) x)
      match z.outcome with
      | .incomplete => true
      | .complete j dec =>
        let ack := observeStep dec
        let grant := issued x t ack
        let a' := revise a i x grant
        let pass := intact t.action u
        let want := ideal i s.checks (spend s.masks i) pass x
        if j = i ∧ z.used = (feed (g u) x).length ∧ snapshot (dec,z.state) = snapshot want ∧
            (grant = true → pass = true) ∧ agrees a' z.state.masks = true then
          monitor H cfg probe (next u ack) z.buffer a' z.state xs
        else true
    else false

variable {r : Nat}

theorem carry_safe (H : Hash d w) (cfg : Config) (probe : Bool)
    (hl : label.length = 8) (P : Flow d w label start r) (a : Pool w)
    (s : State w) (xs : Tape (Raw d w) r) (sub : Covered a s.masks)
    (h : Frontier (names s.masks))
    (ok : fails H (wire cfg) probe (plan P (names a)) s xs = false) :
    monitor H cfg probe P start a s xs = false := by
  induction P generalizing a s with
  | done guess => cases xs; exact ok
  | @step b r i g next ih =>
    cases xs with
    | cons x xs =>
      cases go : valid (wire cfg) s.checks (names a) i with
      | false => simp only [monitor,go,Bool.false_eq_true,ite_false]
      | true =>
        obtain ⟨live,enabled,matchPad⟩ := can_send _ _ sub h _ _ _ go
        have rang := of_decide_eq_true go
        have hi : i < 2^31 := rang.2.1.resolve_right (by simp [wire])
        let u := tag H ((maskOf a i).getD 0) x
        let t := turn (g u).last
        let pass := intact t.action u
        let want := ideal i s.checks (spend s.masks i) pass x
        let ack := observeStep want.1
        let grant := issued x t ack
        let a' := revise a i x grant
        let out := execute H (wire cfg) s i (t.action.body x)
        simp only [plan,live,ite_true,fails] at ok
        rw [← matchPad] at ok
        change (if valid (wire cfg) s.checks (names s.masks) i then
          if snapshot out = snapshot want ∧ guessed u t x = false then
            fails H (wire cfg) probe (plan (next u (observeStep out.1))
              (change (names a) i (echo i t (observeStep out.1)))) out.2 xs
          else true else false) = false at ok
        rw [ite_eq_left enabled] at ok
        split at ok
        next good =>
          have eq := (snapshot_exact _ _).mp good.1
          have yes : grant = echo i t ack ∧ (grant = true → pass = true) :=
            echo_correct i s.checks (spend s.masks i) u t x good.2
          have bob : want.2.masks = revise s.masks i x pass := bob_reserve ..
          have sub' : Covered a' want.2.masks := by
            rw [bob]
            exact covered_step _ _ sub h _ live _ _ _ yes.2
          have h' : Frontier (names want.2.masks) := by
            rw [bob,revise_names]
            exact frontier_step _ h i (sub i live).1 pass
          have rest : fails H (wire cfg) probe (plan (next u ack) (names a')) want.2 xs =
              false := by
            rw [eq] at ok
            unfold a'
            rw [revise_names,yes.1]
            exact ok
          have tail := ih u ack a' want.2 xs sub' h' rest
          rw [monitor,ite_eq_left go]
          have e : window 2 H cfg label b s (feed (g u) x) =
              ⟨.complete i want.1,(feed (g u) x).length,remaining (g u),want.2⟩ := by
            rw [batch_exact H cfg s _ x hl rang.1 hi]
            change Receiver.Result.mk (.complete i out.1) _ _ out.2 = _
            rw [eq]
          dsimp only
          rw [e]
          dsimp only
          rw [ite_eq_left ⟨rfl,rfl,rfl,yes.2,(agrees_iff _ _).mpr sub'⟩]
          exact tail
        next => contradiction

def incidents (keys : List K) (hash : K → Hash d w) (cfg : Config) (probe : Bool)
    (P : Flow d w label start r) (c : Nat) (ns : List Nat) :=
  joint keys ns fun k p => mass (WC.tapes (words (Wd d w)) r) fun xs =>
    flag (monitor (hash k) cfg probe P start p ⟨p,c⟩ xs)

theorem reduction (keys : List K) (hash : K → Hash d w) (cfg : Config) (probe : Bool)
    (P : Flow d w label start r) (hl : label.length = 8) (c : Nat) (ns : List Nat)
    (front : Frontier ns) :
    incidents keys hash cfg probe P c ns ≤ bad keys hash (wire cfg) probe (plan P ns) c ns := by
  apply mass_mono
  intro k
  apply Ticket.mass_mono_mem
  intro p hp
  have en : names p = ns := stock_names ns p hp
  apply mass_mono
  intro xs
  cases e : fails (hash k) (wire cfg) probe (plan P ns) ⟨p,c⟩ xs with
  | true => simp [flag]; split <;> omega
  | false =>
    have ok := carry_safe (hash k) cfg probe hl P p ⟨p,c⟩ xs
      (fun j mem => ⟨mem,rfl⟩) (by rw [← en] at front; exact front) (by rw [en]; exact e)
    simp [ok,flag]

theorem pilot3_carry (cfg : Config) (probe : Bool) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat) :
    2^64 * 2^8448 * incidents (byteKeys 1064) pilot3Hash cfg probe P c Octet.up ≤
      ((2*r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
  apply Nat.le_trans (Nat.mul_le_mul_left (2^64 * 2^8448)
    (reduction (byteKeys 1064) pilot3Hash cfg probe P hl c Octet.up roots))
  exact pilot3_renewal probe c cfg (plan P Octet.up)

/-- No guesses after silence. Genuine ACKs can still be dropped or changed. -/
def silent : {r : Nat} → Tree d w m r → Prop
  | _, .done _ => True
  | _, .step _ turnAt next => (∀ u, (turnAt u).back none = none) ∧
      ∀ u ack, silent (next u ack)

def forget : {r : Nat} → Tree d w m r → Renewal.Tree d w m r
  | _, .done guess => .done guess
  | _, .step j act next => .step j (fun u => (act u).action)
      (fun u ack => forget (next u ack))

theorem silent_eq (H : Hash d w) (cfg : Rules) (probe : Bool) (P : Tree d w m r)
    (s : State w) (xs : Tape (Raw d w) r) (h : silent P) :
    fails H cfg probe P s xs = Renewal.fails H cfg probe (forget P) s xs := by
  induction P generalizing s with
  | done => cases xs; rfl
  | step j act next ih =>
    cases xs with
    | cons x xs =>
      rw [silent] at h
      simp only [fails,forget,Renewal.fails,guessed,h.1,reduceCtorEq,decide_false,
        Bool.and_false,and_true]
      split
      · split
        · exact ih _ _ _ _ (h.2 _ _)
        · rfl
      · rfl

theorem pilot3_silent (cfg : Config) (probe : Bool) (P : Flow 1024 8 label [] r)
    (hl : label.length = 8) (c : Nat) (passive : silent (plan P Octet.up)) :
    2^64 * 2^8448 * incidents (byteKeys 1064) pilot3Hash cfg probe P c Octet.up ≤
      ((r + extra probe) * 2^8448 + r * 2^64) *
        total 1024 8 r (byteKeys 1064).length Octet.up := by
  apply Nat.le_trans (Nat.mul_le_mul_left (2^64 * 2^8448)
    (reduction (byteKeys 1064) pilot3Hash cfg probe P hl c Octet.up roots))
  have e : bad (byteKeys 1064) pilot3Hash (wire cfg) probe (plan P Octet.up) c Octet.up =
      Renewal.bad (byteKeys 1064) pilot3Hash (wire cfg) probe (forget (plan P Octet.up)) c
        Octet.up := by
    simp only [bad,Renewal.bad,losses,Renewal.losses,silent_eq _ _ _ _ _ _ passive]
  rw [e]
  exact Renewal.pilot3_renewal probe c cfg (forget (plan P Octet.up))

end Retry.Renewal.Returns
