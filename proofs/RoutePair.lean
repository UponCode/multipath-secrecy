import Matching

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

open Returns (Batch Cache Packets names Frontier drop_offer offset)
variable {label : Bytes} {start : Cache d w}

/-!
# Two and three route adapters
The same network proof can use either fixed route count. Each branch
calls Receiver.window on the actual number of envelopes. No zero route
or synthetic packet is inserted. A complete unsolicited set has a fixed
last share, while a transmission permits one unknown shifted share.
-/

namespace Two
/-- Scan arbitrary public bytes, requiring that no name completes yet. -/
def prepare (label : Bytes) : Cache d w → Packets → Option (Cache d w)
  | b, [] => some b
  | b, a::rest =>
    match (parseEnvelope d w 1 label a).frame? with
    | none => prepare label b rest
    | some f =>
      let more := offer 2 f b
      match complete 2 more f.name with
      | none => prepare label more rest
      | some _ => none

theorem prepare_sound (H : Hash d w) (cfg : Config) (label : Bytes)
    (s : State w) (b p : Cache d w) (xs ys : Packets) (ok : prepare label b xs = some p) :
    window 1 H cfg label b s (xs ++ ys) =
      let z := window 1 H cfg label p s ys
      { z with used := z.used + xs.length } := by
  induction xs generalizing b with
  | nil =>
    simp only [prepare,Option.some.injEq] at ok
    subst b; rfl
  | cons a xs ih =>
    rw [List.cons_append]
    cases e : (parseEnvelope d w 1 label a).frame? with
    | none =>
      rw [window_skip _ e,ih b (by simpa only [prepare,e] using ok)]
      rfl
    | some f =>
      cases q : complete 2 (offer 2 f b) f.name with
      | some t => simp only [prepare,e,q] at ok; contradiction
      | none =>
        rw [window_more _ e q,ih _ (by simpa only [prepare,e,q] using ok)]
        rfl

structure Last (d w : Nat) where
  right : Bool
  a : Body d w
  edit : Edit (Wd d w)
  auth : Pad w

def port (r : Bool) := if r then 1 else 0

def waiting (a : Body d w) (r : Bool) :=
  if r then [some a,none] else [none,some a]

def insertLast (a y : Body d w) (r : Bool) : Tuple d w 1 :=
  if r then .cons a (.cons y .nil) else .cons y (.cons a .nil)

open Multipath (combine)
def action (e : Last d w) : Action d w 1 where
  edit := offset e.a.1 e.edit
  claimed := e.auth ^^^ e.a.2
  body x := insertLast e.a (e.edit.apply x,e.auth) e.right
  value_eq := by
    intro x
    cases e.right <;> cases e.edit <;>
      simp only [insertLast,combine,firsts,offset,Edit.apply,ite_true,
        Bool.false_eq_true,ite_false] <;> ac_rfl
  tag_eq := by
    intro x
    cases e.right <;>
      simp only [insertLast,combine,seconds,ite_true,Bool.false_eq_true,ite_false] <;> ac_rfl

structure Duo (d w : Nat) (label : Bytes) (start : Cache d w) (i : Nat) where
  bytes : Packets
  pending : Cache d w
  last : Last d w
  scan : prepare label start bytes = some pending
  ready : slotsOf pending i = some (waiting last.a last.right)

variable {label : Bytes} {start : Cache d w} {i : Nat}

def packet (i : Nat) (e : Last d w) (x : Raw d w) : Frames.Frame (Body d w) :=
  ⟨i,port e.right,(e.edit.apply x,e.auth)⟩

def feed (g : Duo d w label start i) (x : Raw d w) : Packets :=
  let f := packet i g.last x
  g.bytes ++ [(f.route,encodeEnvelope d w label f)]

def remaining (g : Duo d w label start i) := drop g.pending i

theorem last_complete (g : Duo d w label start i) (x : Raw d w) :
    complete 2 (offer 2 (packet i g.last x) g.pending) i =
      some ((action g.last).body x) := by
  rw [complete,slotsOf_offer]
  simp only [packet,ite_true,g.ready,Option.getD_some,action]
  cases g.last.right <;> rfl

theorem batch_exact (H : Hash d w) (cfg : Config) (s : State w)
    (g : Duo d w label start i) (x : Raw d w)
    (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2^31) :
    window 1 H cfg label start s (feed g x) =
      let ds := execute H (wire cfg) s i ((action g.last).body x)
      ⟨.complete i ds.1,(feed g x).length,remaining g,ds.2⟩ := by
  let f := packet i g.last x
  have hr : f.route < 2 := by
    change port g.last.right < 2
    cases g.last.right <;> decide
  have hf : (parseEnvelope d w 1 label (f.route,encodeEnvelope d w label f)).frame? = some f := by
    rw [parse_encode label f hl lo (show i < 2^32 by omega) hr (by omega)]; rfl
  unfold feed
  rw [prepare_sound H cfg label s _ _ _ _ g.scan]
  rw [window_full [] hf (last_complete g x),drop_offer]
  simp only [execute,hi,ite_true,List.length_append,List.length_cons,List.length_nil]
  rw [Nat.add_comm 1]
  rfl

end Two

inductive Segment (d w : Nat) (label : Bytes) (b : Cache d w) (i : Nat) : Nat → Type where
  | duo (g : Two.Duo d w label b i) : Segment d w label b i 1
  | trio (g : Batch d w label b i) : Segment d w label b i 2

variable {i : Nat}
def remaining : {n : Nat} → Segment d w label start i n → Cache d w
  | _, .duo g => Two.remaining g
  | _, .trio g => Returns.remaining g

def feed : {n : Nat} → Segment d w label start i n → Raw d w → Packets
  | _, .duo g => Two.feed g
  | _, .trio g => Returns.feed g

def content : {n : Nat} → Segment d w label start i n → Action d w n
  | _, .duo g => Two.action g.last
  | _, .trio g => (Returns.turn g.last).action

def fixedLast : {n : Nat} → Segment d w label start i n → Edit (Wd d w)
  | _, .duo g => g.last.edit
  | _, .trio g => g.last.edit

theorem fixed_content (b : Segment d w label start i m) (x y : Raw d w) (u : Pad w)
    (z : Raw d w) (constant : fixedLast b = .overwrite z) :
    feed b x = feed b y ∧ intact (content b) u = false := by
  cases b with
  | duo g =>
    change g.last.edit = _ at constant
    simp only [feed,Two.feed,Two.packet,constant,Edit.apply,content,Two.action,
      intact,offset,and_self]
  | trio g =>
    change g.last.edit = _ at constant
    simp only [feed,Returns.feed,Returns.packet,constant,Edit.apply,content,Returns.turn,
      intact,offset,and_self]

theorem segment_exact (H : Hash d w) (cfg : Config) (s : State w)
    (g : Segment d w label start i m) (x : Raw d w)
    (hl : label.length = 8) (lo : 8 ≤ i) (hi : i < 2^31) :
    window m H cfg label start s (feed g x) =
      let ds := execute H (wire cfg) s i ((content g).body x)
      ⟨.complete i ds.1,(feed g x).length,remaining g,ds.2⟩ := by
  cases g with
  | duo b => exact Two.batch_exact H cfg s b x hl lo hi
  | trio b => exact Returns.batch_exact H cfg s b x hl lo hi

end Retry.Renewal.Post
