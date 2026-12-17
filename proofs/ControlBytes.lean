import Certified

set_option autoImplicit false

namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime

namespace Transition
variable {X : Type}

open KeyGrowth (outOf padOf)

/-- Public labels. The external derivation of the new label is not modelled. -/
structure Labels where
  old : BitVec 64
  next : BitVec 64

def header (purpose : BitVec 8) : Bytes := [73,67,45,67,84,76,2,purpose,6,1]

def fields (l : Labels) : Bytes := toBytes 8 l.old ++ toBytes 8 l.next

def ticketText (l : Labels) : Text :=
  ofBytes 8192 (header 5 ++ fields l ++ [3,0,0,0,8,0,0,0,9,0,0,0,10] ++ List.replicate 985 0)

def provisioned (s : Full) : Bytes :=
  s.1 ++ s.2.1 ++ s.2.2.flatMap (fun row => toBytes 16 row.2)

def receiptText (l : Labels) (s : Full) : Bytes :=
  header 6 ++ [2] ++ fields l ++ provisioned s ++ List.replicate 581 0

def digest6 (l : Labels) : Digest := fun s h =>
  receipt h (fun i => ofBytes 5760 (((receiptText l s).drop (720*i.val)).take 720))

def configure (l : Labels) (p : Policy X) : Contract X :=
  ⟨11,{p with text := ticketText l},digest6 l⟩

def wireTicket (t : Packet) : Bytes :=
  [0,0,0,11] ++ toBytes 1024 t.1 ++ toBytes 16 t.2

def documents6 (l : Labels) (k : Bytes) (a b c d : Block) : Bytes × Bytes :=
  let v := bundle a b c
  let s := unpack (outOf v)
  let u := padOf v
  let enc := ticketText l ^^^ outOf (g := 8192) (w := 128) d
  let t := (enc,tag (dataHash k) (padOf (g := 8192) (w := 128) d) enc)
  let z := digest6 l s (outOf (g := 5888) (w := 512) u) ^^^
    padOf (g := 5888) (w := 512) u
  (wireTicket t,toBytes 64 z)

theorem documents_used (l : Labels) (k : Bytes) (a b c d : Block) (p : Policy X) :
    let v := bundle a b c
    let s := unpack (outOf v)
    let u := padOf v
    let e := configure l p
    let t := sealed e.policy k d
    let z := e.digest s (outOf (g := 5888) (w := 512) u) ^^^
      padOf (g := 5888) (w := 512) u
    documents6 l k a b c d = (wireTicket t,toBytes 64 z) ∧
    ∀ ref, send e.policy e.digest ref k a b c d = check e.policy ref k s t z :=
  ⟨rfl,fun _ => rfl⟩

theorem receipt_equal (x y : Receipt) : toBytes 64 x = toBytes 64 y ↔ x = y := by
  constructor
  · intro e
    have h := congrArg (ofBytes 512) e
    rwa [ofBytes_toBytes 64 x rfl,ofBytes_toBytes 64 y rfl] at h
  · intro e; rw [e]

/-- Any non-echo passing verification incurs the ticket alarm. -/
theorem altered (p : Policy X) (k : Bytes) (d : Block) (u : Packet)
    (different : u ≠ sealed p k d)
    (valid : tag (dataHash k) (padOf (g := 8192) (w := 128) d) u.1 = u.2) :
    forgery k (sealed p k d) u = true := by
  exact ((ticket_check k (sealed p k d).1 (padOf (g := 8192) (w := 128) d) u).mp
    valid).resolve_left different

/-- A list of candidates corresponds to the path before the first successful
comparison. A later guess cannot cause an earlier opening. -/
def opens (z : Receipt) : List Receipt → Bool
  | [] => false
  | t::ts => if toBytes 64 t = toBytes 64 z then true else opens z ts

theorem before_issue (z : Receipt) (ts : List Receipt) :
    opens z ts = true ↔ z ∈ ts := by
  induction ts with
  | nil => simp [opens]
  | cons t ts ih => by_cases e : t = z <;> simp [opens,receipt_equal,e,Ne.symm,ih]

/-- Durable high-water mark. The update is committed only with an acceptance. -/
def watermark (seen id : Nat) (accepted : Bool) :=
  if accepted then max seen id else seen

def advance (seen : Nat) : List (Nat × Bool) → Nat
  | [] => seen
  | (id,b)::tail => advance (watermark seen id b) tail

theorem rises (seen : Nat) (history : List (Nat × Bool)) :
    seen ≤ advance seen history := by
  induction history generalizing seen with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    obtain ⟨id,b⟩ := e
    rw [advance]
    apply Nat.le_trans _ (ih _)
    cases b <;> simp [watermark]
    exact Nat.le_max_left _ _

theorem overtaken (seen older newer : Nat) (lt : older < newer)
    (tail : List (Nat × Bool)) :
    older ≤ advance seen ((newer,true)::tail) := by
  rw [advance]
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_max_right seen newer))
    (rises _ _)

theorem honest_ticket (l : Labels) (p : Policy X) (k : Bytes) (d : Block) :
    let t := sealed (configure l p).policy k d
    tag (dataHash k) (padOf (g := 8192) (w := 128) d) t.1 = t.2 ∧
      t.1 ^^^ outOf (g := 8192) (w := 128) d = ticketText l :=
  ⟨rfl,Counting.xor_cancel_right _ _⟩

def exampleSlot (id : Nat) (sent : Bool) : Slot 16 :=
  ⟨id,sent,none,fun _ => none⟩

/-- A refusal ahead of and between the reserved names. -/
theorem displaced :
    let slots := [exampleSlot 40 false,exampleSlot 8 true,exampleSlot 41 false,
      exampleSlot 9 true,exampleSlot 10 true,exampleSlot 11 true]
    let pay : Pay 1024 16 := [none,some 1,none,some 2,some 3,some 4]
    ready 11 slots pay = true ∧ pick 6 (takeMarks 11 slots pay) pay = [1,2,3,4] := by
  decide +kernel

end Transition

end Lifetime
end Retry.Renewal.Onward
