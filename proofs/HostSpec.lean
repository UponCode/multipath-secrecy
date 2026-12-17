import HostDevice

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Specification of one registered pair. It extends StreamMachine by block values,
spending, the site ledger and epochs. An action changes the two devices, the
site or the epoch. Results are prepared in `box` and shown at most once. A
prepared result can be lost at any time. The environment chooses all actions
and arguments. Marks, files and process memory do not occur here.
-/

/-- What a caller of the controller can receive. -/
inductive Shown where
  | frames (xs : List Bytes)
  | reply (ack : Option Bytes)
  | verdict (ok : Bool)
  | recovered (x : Recovered)
  | settled (retired : Bool)
  | batch (b : Batch)
  | document (d : Bytes)
  | epoch (n : Nat)
deriving DecidableEq

structure State where
  dev : Ref → Option Device
  /-- Successor stores that are written but not yet in place. -/
  ready : Ref → Option Device
  site : Option SiteRow
  epoch : Nat
  off : Bool
  /-- The send that still awaits its single comparison. -/
  sent : Ref → Option (Nat × Material)
  /-- The batch taken from Alice. True after Bob's equal blocks are taken too. -/
  hold : Option (Batch × Bool)
  box : Option Shown

def Ref.next (r : Ref) : Ref := ⟨r.role,r.index+1⟩

def ledgerOf (s : SiteRow) : Commit.Ledger :=
  ⟨⟨⟨s.epoch,s.serial,s.sender,s.receiver⟩,s.owner,s.revoked⟩,s.stamp,s.spent⟩

def writeBack (s : SiteRow) (l : Commit.Ledger) : SiteRow :=
  {s with epoch := l.site.point.epoch, serial := l.site.point.serial,
          sender := l.site.point.sender, receiver := l.site.point.receiver,
          owner := l.site.owner, revoked := l.site.revoked, stamp := l.stamp, spent := l.spent}

/-- One committed registry transaction of the proved ledger model. -/
def siteApply (s : SiteRow) (q : Commit.Request) : Option SiteRow :=
  (Commit.transaction (ledgerOf s) q).map (writeBack s)

def Usable (d : Device) : Prop := d.closed = false ∧ d.locked = false ∧ d.abandoned = false

/-- The receiver is neither frozen for a handoff nor waiting for activation. -/
def Serving (d : Device) : Prop := d.phase ≠ 1 ∧ d.phase ≠ 2

namespace Spec

def batch (d : Device) (ns : List Nat) (keys : List Bytes) : Batch :=
  ⟨d.label,d.depth,ns,keyIds d.label ns,keys⟩

/-- The bytes of blocks 8, 9 and 10 without their trailing tag masks. -/
def pads (x y z : Bytes) : Bytes := x.take 1024 ++ y.take 1024 ++ z.take 1024

def closing (d : Device) (issuer : Bool) (doc : Bytes) (place : Ref) : Device :=
  {d with chunks := d.chunks.filter fun x => x.1 ∉ [8,9,10,11], recovery := [], closed := true,
          record := some ⟨issuer,d.label+1,doc,place⟩}

def heir (C : Crypto) (d : Device) (x y z : Bytes) (role : Role) : Device :=
  let p := pads x y z
  freshDevice (C.secret p) (d.label+1) (d.depth+1) d.checkCap d.answerCap d.startCap d.sessionCap role
    (if role = .alice then some ⟨C.receiptKey p,C.receiptMasks p,d.label,8⟩ else none)

def ticket (C : Crypto) (d : Device) (carrier : Bytes) : Bytes :=
  C.ticket .alice d.dataKey d.label (d.label+1) [8,9,10] 11 carrier

def receipt (C : Crypto) (d : Device) (x y z : Bytes) : Bytes :=
  let p := pads x y z
  C.receipt .alice (C.receiptKey p) (C.receiptMasks p) d.label (d.label+1) (C.secret p)

/-- The eight root masks in name order, if all are present. -/
def roots (d : Device) : List Bytes :=
  (Sql.ordered ((Sql.names d.masks).filter fun i => 8 ≤ i && i ≤ 15)).filterMap (Sql.value d.masks)

def secretOf (d : Device) : Option Bytes :=
  if (roots d).length = 8 then some (d.dataKey ++ d.roundKey ++ (roots d).flatten) else none

end Spec

open Spec

/-- A complete set as it arrives on the two routes: name, joined round value and
joined tag. The bytes are the environment's, whether or not Alice sent them. -/
def Spec.join (x y : Bytes) : Option (Nat × Bytes × Bytes) :=
  if x.length = 1108 ∧ y.length = 1108 ∧ number (slice x 0 4) = number (slice y 0 4) then
    some (number (slice x 0 4),xorBytes (slice x 4 1092) (slice y 4 1092),
      xorBytes (x.drop 1092) (y.drop 1092))
  else none

/-- Blocks 8 to 11 still held for the handoff. -/
def Spec.reserved (d : Device) : Nat := ((Sql.names d.chunks).filter fun i => 8 ≤ i && i ≤ 11).length

/-- The least usable root. -/
def Spec.first (d : Device) : Option Nat := ((Sql.names d.masks).filter (· < parentLimit)).min?

/-- The sender and the receiver of the current epoch. -/
def State.alice (s : State) : Ref := ⟨.alice,s.epoch⟩
def State.bob (s : State) : Ref := ⟨.bob,s.epoch⟩

def State.withDev (s : State) (r : Ref) (d : Device) : State := {s with dev := put s.dev r (some d)}

/-- Allowed actions. All device actions need a pair that is not stopped. -/
inductive Step (C : Crypto) : State → State → Prop where
  | start {s : State} {d : Device} {i : Nat} {pad sample : Bytes}
      (on : s.off = false) (at_ : s.dev s.alice = some d) (use : Usable d)
      (lo : 8 ≤ i) (hi : i < parentLimit) (mask : Sql.value d.masks i = some pad)
      (cap : d.starts < d.startCap) (idle : d.outstanding = 0) (size : sample.length = 2192)
      (least : Spec.first d = some i) (kept : min 4 d.starts ≤ Spec.reserved d)
      (answers : d.answers < d.answerCap) :
      Step C s {s.withDev s.alice (Spec.start C d i pad sample) with
        sent := put s.sent s.alice (some (i,Spec.cut (slice sample 0 1088))),
        box := some (.frames [(frames C d.roundKey pad i sample).1,(frames C d.roundKey pad i sample).2])}
  | receive {s : State} {d : Device} {i : Nat} {x y raw claimed : Bytes}
      (set_ : Spec.join x y = some (i,raw,claimed))
      (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d) (phase : d.phase = 0)
      (lo : 8 ≤ i) (hi : i < parentLimit) (budget : d.checks < d.checkCap)
      (new : (Spec.receive C d i raw claimed).1 ≠ none →
        Spec.New {d with masks := Sql.without d.masks i} i) :
      Step C s {s.withDev s.bob (Spec.receive C d i raw claimed).2 with
        box := some (.reply (Spec.receive C d i raw claimed).1)}
  /-- The flag says whether the process still remembers the send. -/
  | finish {s : State} {d : Device} {i : Nat} {echo : Bytes} (live : Option Material)
      (on : s.off = false) (at_ : s.dev s.alice = some d) (use : Usable d)
      (budget : d.answers < d.answerCap) (known : ∀ m, live = some m → s.sent s.alice = some (i,m))
      (good : (Spec.finish d live i echo).1 = true →
        d.outstanding = i ∧ 8 ≤ i ∧ i < parentLimit ∧ Spec.New d i) :
      Step C s {s.withDev s.alice (Spec.finish d live i echo).2 with
        sent := if live.isSome then put s.sent s.alice none else s.sent,
        box := some (.verdict (Spec.finish d live i echo).1)}
  | fence {s : State} {d : Device} {i : Nat}
      (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d) (phase : Serving d) :
      Step C s (s.withDev s.bob {d with floor := max d.floor i})
  /-- Alice drops an application send after Bob's floor has passed it. -/
  | settle {s : State} {d e : Device}
      (on : s.off = false) (at_ : s.dev s.alice = some d) (use : Usable d)
      (app : 12 ≤ d.outstanding) (other : s.dev s.bob = some e) (passed : d.outstanding ≤ e.floor) :
      Step C s {(s.withDev s.alice {d with outstanding := 0}) with box := some (.settled false)}
  | recover {s : State} {d : Device} {row : Nat × Bytes × Bytes}
      (on : s.off = false) (at_ : s.dev s.bob = some d) (has : row ∈ d.recovery) :
      Step C s {s with box := some (.recovered (.ack row.2.1))}
  | resend {s : State} {d : Device} {row : Nat × Bytes × Bytes}
      (on : s.off = false) (at_ : s.dev s.alice = some d) (has : row ∈ d.recovery) :
      Step C s {s with box := some (.recovered (.frames row.2.1 row.2.2))}
  | issue {s : State} {d : Device} {ns : List Nat} {keys : List Bytes}
      (on : s.off = false) (at_ : s.dev s.alice = some d) (use : Usable d) (idle : d.outstanding = 0)
      (order : ns = Sql.application d ns.length) (many : 1 ≤ ns.length ∧ ns.length ≤ 250)
      (has : Keys d ns keys) :
      Step C s {s.withDev s.alice (take d ns) with hold := some (Spec.batch d ns keys,false)}
  | fetch {s : State} {d : Device} {ns : List Nat} {keys : List Bytes}
      (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d) (phase : Serving d)
      (held : s.hold = some (Spec.batch d ns keys,false)) (has : Keys d ns keys) :
      Step C s {s.withDev s.bob (take d ns) with hold := some (Spec.batch d ns keys,true)}
  /-- Bob's blocks for the request are gone, but they differ from Alice's. -/
  | mismatch {s : State} {d : Device} {ns : List Nat} {keys : List Bytes}
      (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d) (has : Keys d ns keys) :
      Step C s {s.withDev s.bob (take d ns) with hold := none}
  /-- A registry transaction that spends no block. -/
  | site {s : State} {x y : SiteRow} (q : Commit.Request)
      (at_ : s.site = some x) (none_ : q.names = []) (commit : siteApply x q = some y) :
      Step C s {s with site := some y}
  /-- The registry spends exactly the names of the batch taken from both sides. -/
  | spend {s : State} {x y : SiteRow} {b : Batch} (q : Commit.Request) (on : s.off = false)
      (at_ : s.site = some x) (kind : q.kind = 2) (held : s.hold = some (b,true))
      (names : q.names = b.names) (epoch : q.point.epoch = s.epoch)
      (label : b.label = x.low + s.epoch) (range : b.label ≤ x.high)
      (commit : siteApply x q = some y) :
      Step C s {s with site := some y, hold := none, box := some (.batch b)}
  | stop {s : State} : Step C s {s with off := true}
  | retired {s : State} (off : s.off = true) : Step C s {s with box := some (.settled true)}
  | freeze {s : State} {d : Device} (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d)
      (phase : d.phase ≤ 1) (more : d.depth + 1 < d.sessionCap) :
      Step C s (s.withDev s.bob {d with phase := 1})
  | handOver {s : State} {d : Device} {x y z c : Bytes} (on : s.off = false)
      (at_ : s.dev s.alice = some d) (use : Usable d) (idle : d.outstanding = 0)
      (first : d.record = none) (more : d.depth + 1 < d.sessionCap)
      (has : (Sql.whole d).take 4 = [(8,x),(9,y),(10,z),(11,c)])
      (size : (C.secret (pads x y z)).length = 2272) :
      Step C s {s.withDev s.alice (closing d true (ticket C d c) s.alice.next) with
        ready := put s.ready s.alice.next (some (heir C d x y z .alice))}
  | offered {s : State} {d : Device} {h : Handover} (on : s.off = false)
      (at_ : s.dev s.alice = some d) (has : d.record = some h) (mine : h.issuer = true) :
      Step C s {s with box := some (.document h.document)}
  | takeOver {s : State} {d : Device} {x y z c : Bytes} {h : Handover} {a : Device} (on : s.off = false)
      (offer : s.dev s.alice = some a) (has_ : a.record = some h) (mine : h.issuer = true)
      (at_ : s.dev s.bob = some d) (use : Usable d) (phase : d.phase = 1)
      (first : d.record = none) (more : d.depth + 1 < d.sessionCap)
      (v8 : Sql.value d.chunks 8 = some x) (v9 : Sql.value d.chunks 9 = some y)
      (v10 : Sql.value d.chunks 10 = some z) (v11 : Sql.value d.chunks 11 = some c)
      (same : h.document = ticket C d c) (size : (C.secret (pads x y z)).length = 2272) :
      Step C s {s.withDev s.bob (closing d false (Spec.receipt C d x y z) s.bob.next) with
        ready := put s.ready s.bob.next (some (heir C d x y z .bob))}
  /-- A refused ticket spends its carrier. -/
  | refuse {s : State} {d : Device} (on : s.off = false) (at_ : s.dev s.bob = some d) (use : Usable d)
      (phase : d.phase = 1) :
      Step C s (s.withDev s.bob {d with chunks := Sql.without d.chunks 11})
  | adopt {s : State} {r : Ref} {d : Device} (on : s.off = false) (at_ : s.ready r = some d)
      (empty : s.dev r = none) (next : r = s.alice.next ∨ r = s.bob.next) :
      Step C s (s.withDev r d)
  | activate {s : State} {d b : Device} {o : Opening} {h : Handover} (on : s.off = false)
      (at_ : s.dev s.alice.next = some d) (wait : d.opening = some o) (first : d.closed = false)
      (taker : s.dev s.bob = some b) (has : b.record = some h)
      (same : (secretOf d).map (C.receipt .alice o.key o.masks o.old d.label) = some h.document) :
      Step C s (s.withDev s.alice.next {d with opening := none, locked := false})
  | reject {s : State} {d : Device} {o : Opening} (on : s.off = false)
      (at_ : s.dev s.alice.next = some d) (wait : d.opening = some o) (first : d.closed = false) :
      Step C s (s.withDev s.alice.next (if o.left ≤ 1 then
        {d with opening := none, abandoned := true, closed := true}
        else {d with opening := some {o with left := o.left - 1}}))
  | resume {s : State} {d : Device} (on : s.off = false) (at_ : s.dev s.bob.next = some d)
      (use : Usable d) (phase : d.phase = 2) : Step C s (s.withDev s.bob.next {d with phase := 0})
  | advance {s : State} {a b : Device} (on : s.off = false)
      (left : s.dev s.alice.next = some a) (right : s.dev s.bob.next = some b)
      (useA : Usable a) (useB : Usable b) (phase : Serving b) :
      Step C s {s with epoch := s.epoch + 1, hold := none, box := some (.epoch (s.epoch + 1))}
  /-- A prepared result never reaches the caller. -/
  | drop {s : State} : Step C s {s with box := none, hold := none}

/-- Any finite number of actions that show nothing. -/
inductive Reach (C : Crypto) (s : State) : State → Prop where
  | refl : Reach C s s
  | step {t u : State} (h : Reach C s t) (k : Step C t u) : Reach C s u

theorem Reach.trans {C : Crypto} {s t u : State} (a : Reach C s t) (b : Reach C t u) : Reach C s u := by
  induction b with
  | refl => exact a
  | step _ k ih => exact .step ih k

theorem Reach.one {C : Crypto} {s t : State} (k : Step C s t) : Reach C s t := .step .refl k

/-- Histories with the results that were actually shown, in order. -/
inductive History (C : Crypto) (s : State) : List Shown → State → Prop where
  | refl : History C s [] s
  | step {xs : List Shown} {t u : State} (h : History C s xs t) (k : Step C t u) : History C s xs u
  | show_ {xs : List Shown} {t : State} {x : Shown} (h : History C s xs t) (k : t.box = some x) :
      History C s (xs ++ [x]) {t with box := none}

theorem History.reach {C : Crypto} {s t u : State} {xs : List Shown} (h : History C s xs t)
    (k : Reach C t u) : History C s xs u := by
  induction k with
  | refl => exact h
  | step _ k ih => exact .step ih k

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
