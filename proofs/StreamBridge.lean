import StreamLifetime

set_option autoImplicit false
namespace Retry.Renewal.Onward
open Retry.Receiver Retry.Landing Retry.Attempt Retry.Trace Retry.FirstSeen
open Retry.ForeignBound Retry.TargetBound Retry.RootPair Counting
open WC (mass words tag Tape)
open Ledger (Book Entry record reply Chunk draws offsets)
open Post (Slot Move publicTag stamp privateRow Pay localPay remotePay PairView)
open Returns (Cache Frontier names)
variable {d w m r : Nat} {K : Type} {label : Bytes} {start : Cache d w}

namespace Lifetime.Transition.Stream
open Direct (adapt showView paint credit put)
variable {X : Type}

private theorem first_credit (j : Nat) (slot : Slot 16) (id : slot.id = j)
    (e : Entry 1024 16) (v : Option (Pad 16)) (tail : List Block) :
    let b := marked 11 (slot, Post.credited (revise j 0 e) v)
    (if b && decide (j < 12) && e.isSome then (e.map Prod.snd).getD 0 :: tail else tail) =
    (if b then (Post.credited e v).getD 0 :: tail else tail) := by
  by_cases lo : j < 12
  · cases e with
    | none => simp [marked,Post.credited,revise,put,lo]
    | some z =>
      obtain ⟨a,x⟩ := z
      by_cases yes : v = Ledger.Demo.forward 16 (some a) <;>
        simp [marked,Post.credited,revise,put,lo,yes]
  · have e1 : j ∉ [8,9,10] := by simp; omega
    have e2 : j ≠ 11 := by omega
    simp [marked,id,e1,e2]

theorem collect_remote {buf : Cache 1024 16} (P : Net 1024 16 m label buf r)
    (ys : Book 1024 16) (w : Post.Ballot 16) :
    let marks := takeMarks 11 (logOf (shield P) ys) (remotePay (rekey P (fun _ => 0) ys) w)
    collect P ys marks = pick r marks (remotePay ys w) := by
  induction P generalizing ys w with
  | done => simp [collect,pick]
  | @step buf r j a next ih =>
    cases ys with
    | nil => simp [shield,collect,pick,logOf,takeMarks,remotePay]
    | cons z ys =>
      obtain ⟨u,e⟩ := z
      have cons (s : Slot 16) ss y y' :
          takeMarks 11 (s::ss) (y::y') = marked 11 (s,y) :: takeMarks 11 ss y' := rfl
      cases own : a.own with
      | true =>
        simp only [shield,logOf,own,ite_true,rekey,remotePay,cons,collect,pick,ih]
        exact first_credit j (stamp a u (reply e)) rfl e _ _
      | false =>
        simp only [shield,logOf,own,Bool.false_eq_true,ite_false,rekey,remotePay,cons,collect,pick,ih]
        exact first_credit j (stamp a 0 (reply e)) rfl e _ _

/-- The carrier and the renewal material used by the streaming machine are the
ones picked from actual sender credits, even with intervening receiver checks. -/
theorem custody (P : Wide label r) (v : View) (ok : broken (shield P) v = false) :
    let u := visible P v.1 v.2.2
    let marks := takeMarks 11 (logOf (shield P) u.1) u.2.1
    collect P v.1 marks = pick r marks v.2.1 := by
  simp [broken] at ok
  simp only [visible,build,ballot,rekey_log,ok.2]
  exact collect_remote P v.1 (ballot (shield P) v.1)

/-- Profile 6, fixed carrier. Length and the full wire name are checked before
any tag comparison. This decoder is total on arbitrary byte lists. -/
def parseTicket (bs : Bytes) : Option Packet :=
  if bs.length = 1044 ∧ bs.take 4 = [0,0,0,11] then
    some (ofBytes 8192 ((bs.drop 4).take 1024), ofBytes 128 (bs.drop 1028))
  else none

def parseReceipt (bs : Bytes) : Option Receipt :=
  if bs.length = 64 then some (ofBytes 512 bs) else none

theorem from_wire (t : Packet) : parseTicket (wireTicket t) = some t := by
  have cut (xs ys : Bytes) (h : xs.length = 1024) :
      (xs ++ ys).take 1024 = xs ∧ (xs ++ ys).drop 1024 = ys := by
    rw [← h,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  let x := toBytes 1024 t.1
  let y := toBytes 16 t.2
  obtain ⟨a,b⟩ := cut x y (toBytes_length _ _)
  have len : (wireTicket t).length = 1044 := by
    simp only [wireTicket,List.length_append,toBytes_length]; rfl
  unfold parseTicket
  rw [ite_eq_left ⟨len,rfl⟩]
  have drop : (wireTicket t).drop 4 = x ++ y := by
    have h (u v : Bytes) : ([0,0,0,11] ++ u ++ v).drop 4 = u ++ v := by
      rw [List.append_assoc]; rfl
    exact h x y
  rw [show 1028 = 4 + 1024 from rfl,← List.drop_drop,drop,a,b]
  exact congrArg some (Prod.ext (ofBytes_toBytes 1024 t.1 rfl) (ofBytes_toBytes 16 t.2 rfl))

theorem ticket_iff (bs : Bytes) (t : Packet) :
    parseTicket bs = some t ↔ bs = wireTicket t := by
  constructor
  · unfold parseTicket
    split
    next h =>
      intro e
      cases Option.some.inj e
      have a : ((bs.drop 4).take 1024).length = 1024 := by simp [h.1]
      have b : (bs.drop 1028).length = 16 := by simp [h.1]
      simp only [wireTicket,toBytes_ofBytes_of _ a rfl,toBytes_ofBytes_of _ b rfl]
      exact (frame_pieces bs 1024).trans (by rw [h.2])
    next => simp
  · intro e; rw [e,from_wire]

theorem receipt_iff (bs : Bytes) (z : Receipt) :
    parseReceipt bs = some z ↔ bs = toBytes 64 z := by
  constructor
  · unfold parseReceipt
    split
    next h =>
      intro e
      cases Option.some.inj e
      exact (toBytes_ofBytes_of _ h rfl).symm
    next => simp
  · intro e
    rw [e,parseReceipt,ite_eq_left (toBytes_length _ _),ofBytes_toBytes 64 z rfl]

/-- The receiver knows every field of the ticket in advance. Matching the
decrypted text and the tag is equivalent to checking the canonical packet. -/
theorem exact_ticket (bs : Bytes) (l : Labels) (k : Bytes) (d : Block) (p : Policy X) :
    let q := (configure l p).policy
    let mask := KeyGrowth.outOf (g := 8192) (w := 128) d
    let pad := KeyGrowth.padOf (g := 8192) (w := 128) d
    (∃ t, parseTicket bs = some t ∧ t.1 ^^^ mask = ticketText l ∧
      tag (dataHash k) pad t.1 = t.2) ↔ bs = wireTicket (sealed q k d) := by
  intro q mask pad
  constructor
  · rintro ⟨⟨c,t⟩,h,x,y⟩
    rw [ticket_iff] at h
    change c ^^^ mask = ticketText l at x
    change tag (dataHash k) pad c = t at y
    rw [h,← y,(xor_eq_iff _ _ _).mp x]
    rfl
  · intro h
    exact ⟨sealed q k d,(ticket_iff _ _).mpr h,xor_cancel_right (ticketText l) mask,rfl⟩

/-- Non-wrapping public identifiers within one provisioned lineage. -/
def labelAt (base depth : Nat) := toBytes 8 (BitVec.ofNat 64 (base + depth))

theorem unique_label (base i j : Nat) (hi : base + i < 2^64) (hj : base + j < 2^64)
    (eq : labelAt base i = labelAt base j) : i = j := by
  have h := congrArg (fun b => (ofBytes 64 b).toNat) eq
  simp only [labelAt,ofBytes_toBytes 8 _ rfl,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  omega

end Lifetime.Transition.Stream
end Retry.Renewal.Onward
