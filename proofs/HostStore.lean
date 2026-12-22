import HostRuntime

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Meaning of the leaves named in scripts/host_table.py. Each definition stands for
one SQL text, one file operation or one read of process memory. Tables with an
integer primary key are lists of rows, newest first. Only ORDER BY and the key
decide what a query returns.
-/

@[reducible] def parentLimit : Nat := 2147483648
@[reducible] def idLimit : Nat := 4294967296

def mayRefuse : M Unit := look fun _ => ()

/-- A private connection of one call. Closing it has no effect on the file. -/
def connection {α : Type} (body : M α) : M α := do mayRefuse; body

def slice (x : Bytes) (i j : Nat) : Bytes := (x.drop i).take (j - i)

/-! The test of `Endpoint.take_over` on the text of a ticket, written as Python evaluates it: the
operands of `or` from left to right, the first true one ends it, and an index outside the text
raises. -/

/-- `n.to_bytes(8, "big")` for a session label, which is a number here. A number from `2^64` on,
which no label of eight bytes has, gives the last eight bytes. -/
def long (n : Nat) : Bytes := (List.range 8).map fun i => UInt8.ofNat (n / 256^(7-i))

/-- `b[i]` for a byte string. Python raises `IndexError` outside it. -/
def byteAt (b : Bytes) (i : Nat) : M Nat :=
  match b[i]? with
  | some x => pure x.toNat
  | none => raise

/-- `a or b` for two tests: `b` is not evaluated when `a` is true. -/
def orTest (a b : M Bool) : M Bool := do let x ← a; if x then pure true else b

/-- `ROLE_CODES`. -/
def roleCode : Role → Nat | .alice => 1 | .bob => 2

/-- Whether `take_over` on the side `me`, with the other side `other`, refuses the decrypted block `text` as "not a ticket of this
session and version". In the order of the source: the prefix `IC-CTL`; the control version 2; the
purpose 5 (a ticket); the code 6 of the profile; the code of the other side's role; the label `old`
of this session; the label `new` of the next one; the number `count` of the names; a byte other
than zero after the names; names that are not strictly ascending (`names != sorted(set(names))`); a
name under which this side sends (with the direction `alice-to-bob`, Alice sends under every
name). -/
def ticketTest (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) : M Bool :=
  orTest (pure (decide (text.take 6 ≠ [73,67,45,67,84,76]))) <|
  orTest (do let x ← byteAt text 6; pure (decide (x ≠ 2))) <|
  orTest (do let x ← byteAt text 7; pure (decide (x ≠ 5))) <|
  orTest (do let x ← byteAt text 8; pure (decide (x ≠ 6))) <|
  orTest (do let x ← byteAt text 9; pure (decide (x ≠ roleCode other))) <|
  orTest (pure (decide (slice text 10 18 ≠ long old))) <|
  orTest (pure (decide (slice text 18 26 ≠ long new))) <|
  orTest (do let x ← byteAt text 26; pure (decide (x ≠ count))) <|
  orTest (pure ((text.drop (27+4*count)).any fun x => decide (x ≠ 0))) <|
  orTest (pure (!decide (names.Pairwise (· < ·)))) <|
  pure (names.any fun _ => decide (me = .alice))

/-- A test that reads nothing and changes nothing: it gives an answer or raises. -/
def PureTest (m : M Bool) : Prop := (∃ b, m = pure b) ∨ m = raise

theorem PureTest.or {a b : M Bool} (h : PureTest a) (k : PureTest b) : PureTest (orTest a b) := by
  rcases h with ⟨x,rfl⟩ | rfl
  · cases x
    · exact k
    · exact .inl ⟨true,rfl⟩
  · exact .inr rfl

theorem PureTest.at (b : Bytes) (i n : Nat) : PureTest (do let x ← byteAt b i; pure (decide (x ≠ n))) := by
  unfold byteAt
  cases b[i]? with
  | none => exact .inr rfl
  | some x => exact .inl ⟨_,rfl⟩

theorem ticketTest_pure (me other : Role) (old new count : Nat) (names : List Nat) (text : Bytes) :
    PureTest (ticketTest me other old new count names text) := by
  unfold ticketTest
  exact .or (.inl ⟨_,rfl⟩) (.or (.at _ _ _) (.or (.at _ _ _) (.or (.at _ _ _) (.or (.at _ _ _)
    (.or (.inl ⟨_,rfl⟩) (.or (.inl ⟨_,rfl⟩) (.or (.at _ _ _) (.or (.inl ⟨_,rfl⟩)
      (.or (.inl ⟨_,rfl⟩) (.inl ⟨_,rfl⟩))))))))))

attribute [irreducible] ticketTest

def mapEach {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | x :: xs => do let y ← f x; let ys ← mapEach f xs; pure (y :: ys)

def need {α : Type} : Option α → M α
  | some a => pure a
  | none => raise

def Loose.need {α : Type} : Loose α → M α
  | .val a => pure a
  | .other => raise

def xorB (x y : Bytes) : M Bytes := if x.length = y.length then pure (xorBytes x y) else raise

def rule (t : Dispatch.DecisionTree) (a b c d e : Nat) : Nat :=
  Dispatch.evaluate ⟨a,b,c,d,e⟩ (Dispatch.lower t)

-- Process memory
def attr {α : Type} (r : Ref) (f : Handle → α) : M α := memory fun w => (f (w.handle r),w)
def setAttr (r : Ref) (f : Handle → Handle) : M Unit :=
  memory fun w => ((),{w with handle := put w.handle r (f (w.handle r))})
def self? {α : Type} (f : Control → α) : M α := memory fun w => (f w.ctl,w)
def setSelf (f : Control → Control) : M Unit := memory fun w => ((),{w with ctl := f w.ctl})

def dictSet {β : Type} (d : List (Nat × β)) (i : Nat) (x : β) := (i,x) :: d.filter (·.1 ≠ i)
def dictGet {β : Type} (d : List (Nat × β)) (i : Nat) : Option β := (d.find? (·.1 = i)).map (·.2)
def dictPop {β : Type} (d : List (Nat × β)) (i : Nat) := d.filter (·.1 ≠ i)

-- Device store
namespace Sql

def row (r : Ref) : M Store := find fun w => w.store r

/-- A statement on an open device store. None is a violated constraint. -/
def exec {α : Type} (r : Ref) (f : Store → Option (α × Store)) : M α := access fun w =>
  match w.store r with
  | none => none
  | some s => (f s).map fun (a,t) => (a,{w with store := put w.store r (some t)})

def dev {α : Type} (r : Ref) (f : Device → Option (α × Device)) : M α :=
  exec r fun s => (f s.dev).map fun (a,d) => (a,{s with dev := d})

def ask {α : Type} (r : Ref) (f : Device → α) : M α := do let s ← row r; pure (f s.dev)

def setDev (r : Ref) (f : Device → Device) : M Unit := dev r fun d => some ((),f d)

/-- UPDATE with a guard in WHERE. The result is cursor.rowcount. -/
def guarded (r : Ref) (p : Device → Bool) (f : Device → Device) : M Nat :=
  dev r fun d => if p d then some (1,f d) else some (0,d)

def value (t : Table) (i : Nat) : Option Bytes := dictGet t i
def without (t : Table) (i : Nat) : Table := dictPop t i
def names (t : Table) : List Nat := t.map (·.1)
def ordered (xs : List Nat) : List Nat := xs.mergeSort

def insertRow {β : Type} (t : List (Nat × β)) (i : Nat) (x : β) : Option (List (Nat × β)) :=
  if i ∈ t.map (·.1) then none else some ((i,x)::t)

def generation (r : Ref) : M Nat := do let s ← row r; pure s.generation
def mark (r : Ref) : M Nat := do let s ← row r; pure s.mark
def setMark (r : Ref) (n : Nat) : M Unit := exec r fun s => some ((),{s with mark := n})
def setGeneration (r : Ref) (n : Nat) : M Unit := exec r fun s => some ((),{s with generation := n})

/-- total_changes against an earlier reading. Different contents imply a larger
count. An UPDATE to the same value may raise it too. -/
def changed (r : Ref) (before : Store) : M Bool := do
  let now ← row r
  if now = before then choice else pure true

def mask (r : Ref) (i : Nat) : M (Option Bytes) := ask r fun d => value d.masks i
def dropMask (r : Ref) (i : Nat) : M Unit := setDev r fun d => {d with masks := without d.masks i}
def chunk (r : Ref) (i : Nat) : M (Option Bytes) := ask r fun d => value d.chunks i
def dropChunk (r : Ref) (i : Nat) : M Unit := setDev r fun d => {d with chunks := without d.chunks i}

def addMasks (r : Ref) : List (Nat × Bytes) → M Unit
  | [] => pure ()
  | (i,x)::xs => do
    addMasks r xs
    dev r fun d => (insertRow d.masks i x).map fun t => ((),{d with masks := t})

def addChunk (r : Ref) (i : Nat) (x : Bytes) : M Unit :=
  dev r fun d => (insertRow d.chunks i x).map fun t => ((),{d with chunks := t})

def addRecovery (r : Ref) (i : Nat) (x y : Bytes) : M Unit :=
  dev r fun d => (insertRow d.recovery i (x,y)).map fun t => ((),{d with recovery := t})
def dropRecovery (r : Ref) (i : Nat) : M Unit := setDev r fun d => {d with recovery := dictPop d.recovery i}
def recovery (r : Ref) (i : Nat) : M (Option (Bytes × Bytes)) := ask r fun d => dictGet d.recovery i

def firstMask (r : Ref) : M (Option Nat) :=
  ask r fun d => ((names d.masks).filter (· < parentLimit)).min?

def application (d : Device) (n : Nat) : List Nat :=
  (ordered ((names d.chunks).filter (12 ≤ ·))).take n

def whole (d : Device) : List (Nat × Bytes) :=
  (ordered (names d.chunks)).filterMap fun i => (value d.chunks i).map (i,·)

/-- INSERT INTO transition. The primary key allows one record. -/
def addRecord (r : Ref) (h : Handover) : M Unit :=
  dev r fun d => if d.record = none then some ((),{d with record := some h}) else none

def setIntent (r : Ref) (p : Option Ref) : M Unit := exec r fun s => some ((),{s with intent := p})
def intent (r : Ref) : M (Option Ref) := do let s ← row r; pure s.intent

/-- The secret as provisioned: data key, round key, eight root masks. -/
def heldSecret (r : Ref) : M (Option Bytes) := ask r fun d =>
  let roots := (ordered ((names d.masks).filter fun i => 8 ≤ i && i ≤ 15)).filterMap (value d.masks)
  if roots.length = 8 then some (d.dataKey ++ d.roundKey ++ roots.flatten) else none

end Sql

-- Files
def readMark (r : Ref) : M Nat := find fun w =>
  match w.anchor r with
  | some (i,n) => if i = (w.handle r).identity then some n else none
  | none => none

/-- A flushed temporary file, then os.replace as the last operation. An error
means that the old file is still in place. -/
def replace (f : World → World) : M Unit := fun e w =>
  match e.fault with
  | (.none,e) => (.ok (),e,f w)
  | (.refuse,e) | (.late,e) => (.raised,e,w)
  | (.die,e) => (.died,e,w)
  | (.dieLate,e) => (.died,e,(f w).lost)

def publishMark (r : Ref) : M Unit := replace fun w =>
  {w with anchor := put w.anchor r (some ((w.handle r).identity,(w.handle r).mark))}

def peek (r : Ref) : M Store := find fun w => w.store r

/-- _finish, the loop over (anchor, store). A hard link and its removal are two
operations. On Windows a rename is one, which the same states cover. A staged
store without a committed transaction is moved and then refused by peek. -/
def moveStaged (p : Ref) : M Unit := do
  let a ← look fun w => (w.stagedAnchor p,w.anchor p)
  if a.1.isSome then
    if a.2.isNone then durable fun w => {w with anchor := put w.anchor p a.1}
    else mayRefuse
    durable fun w => {w with stagedAnchor := put w.stagedAnchor p none}
  let s ← look fun w => (w.staged p,w.store p)
  if s.1 = some none then raise
  if s.1.isSome then
    if s.2.isNone then durable fun w => {w with store := put w.store p (s.1.getD none)}
    else mayRefuse
    durable fun w => {w with staged := put w.staged p none}

def dropStaged (p : Ref) : M Unit := do
  durable fun w => {w with staged := put w.staged p none}
  durable fun w => {w with stagedAnchor := put w.stagedAnchor p none}

/-- Contents that provision writes for one role. -/
def freshDevice (seed : Bytes) (label depth checkCap answerCap startCap sessionCap : Nat)
    (role : Role) (opening : Option Opening) : Device where
  label := label
  depth := depth
  roundKey := slice seed 1040 2144
  dataKey := slice seed 0 1040
  masks := (List.range 8).reverse.map fun i => (8+i,slice seed (2144+16*i) (2144+16*i+16))
  chunks := []
  startCap := startCap
  checkCap := checkCap
  answerCap := answerCap
  sessionCap := sessionCap
  starts := 0
  checks := 0
  answers := 0
  outstanding := 0
  floor := 0
  phase := if depth ≠ 0 ∧ role = .bob then 2 else 0
  closed := false
  locked := opening.isSome
  abandoned := false
  released := 0
  recovery := []
  opening := opening
  record := none

/-- Where provision writes: under the final name or under the staging name. -/
inductive Slot where
  | final (r : Ref) | staged (r : Ref)

namespace New

def blank : Store := ⟨.alice,⟨0,0,[],[],[],[],0,0,0,0,0,0,0,0,0,0,false,false,false,0,[],none,none⟩,0,0,0,none⟩

/-- path.open("xb"). An existing file is refused. A final name without a committed
store cannot be opened and is kept as a missing one. -/
def create : Slot → M Unit
  | .final r => do
    let there ← look fun w => (w.store r).isSome
    if there then raise else pure ()
  | .staged r => do
    let there ← look fun w => (w.staged r).isSome
    if there then raise else durable fun w => {w with staged := put w.staged r (some none)}

def part : Slot → Part
  | .final r => .store r
  | .staged r => .staged r

/-- The first CREATE TABLE of the transaction. -/
def tables : Slot → M Unit
  | .final r => access fun w => some ((),{w with store := put w.store r (some blank)})
  | .staged r => access fun w => some ((),{w with staged := put w.staged r (some (some blank))})

/-- One INSERT into a table of the new store. -/
def insert (s : Slot) (f : Store → Store) : M Unit :=
  match s with
  | .final r => access fun w => (w.store r).map fun x => ((),{w with store := put w.store r (some (f x))})
  | .staged r => access fun w => match w.staged r with
    | some (some x) => some ((),{w with staged := put w.staged r (some (some (f x)))})
    | _ => none

/-- write_durably(anchor, text) for a new file, whose text may be cut short. -/
def anchor (s : Slot) (i : Nat) : M Unit :=
  match s with
  | .final r => do
    durable fun w => {w with anchor := put w.anchor r (some (0,0))}
    durable fun w => {w with anchor := put w.anchor r (some (i,0))}
  | .staged r => do
    durable fun w => {w with stagedAnchor := put w.stagedAnchor r (some (0,0))}
    durable fun w => {w with stagedAnchor := put w.stagedAnchor r (some (i,0))}

/-- path.unlink(). -/
def remove : Slot → M Unit
  | .final r => durable fun w => {w with store := put w.store r none}
  | .staged r => durable fun w => {w with staged := put w.staged r none}

end New

-- Policy
namespace Policy

def read : M Policy := find fun w => w.policy
def edit (f : Policy → Policy) : M Unit := access fun w =>
  w.policy.map fun p => ((),{w with policy := some (f p)})
def guarded (p : Policy → Bool) (f : Policy → Policy) : M Nat := access fun w =>
  w.policy.map fun q => if p q then (1,{w with policy := some (f q)}) else (0,w)

end Policy

-- Site registry
namespace Site

def read (pair : Nat) : M (Option SiteRow) := look fun w => w.site.filter (·.pair = pair)
def edit (pair : Nat) (f : SiteRow → SiteRow) : M Unit := access fun w =>
  some ((),{w with site := w.site.map fun s => if s.pair = pair then f s else s})

/-- INSERT INTO spent for all names. The primary key is (pair, epoch, name). -/
def spend (pair epoch : Nat) (names : List Nat) : M Unit := access fun w =>
  w.site.bind fun s =>
    if s.pair = pair then
      (Commit.insertAll s.spent (names.map (epoch,·))).map fun rows =>
        ((),{w with site := some {s with spent := rows}})
    else none

end Site

inductive Word where
  | handedOut | taken | needsNew | refused | opened | waitingReceipt
  | retired | closed | waitingActivation | frozen | pending | open
deriving DecidableEq

structure Answer where
  state : Word
  document : Bytes

/-- StreamPosition built by the store itself. -/
structure Spot where
  session : Nat
  generation : Nat
  name : Nat
deriving DecidableEq

structure Status where
  state : Word
  outstanding : Option Spot
  startsLeft : Nat
  answersLeft : Nat
  prefixFailed : Bool

inductive Purpose where | local | ticket
deriving DecidableEq

/-- ToeplitzHash.tag refuses other widths. -/
def Endpoint.roundTag (C : Crypto) (r : Ref) (pad value : Bytes) : M Bytes := do
  let k ← attr r Handle.roundKey
  if pad.length = 16 ∧ value.length = 1088 then pure (C.roundTag k pad value) else raise

/-- `row is not None and compare_digest(round_hash.tag(row[0], raw), claimed)`. -/
def Endpoint.verify (C : Crypto) (r : Ref) (row : Option Bytes) (raw claimed : Bytes) : M Bool :=
  match row with
  | none => pure false
  | some pad => do let t ← Endpoint.roundTag C r pad raw; pure (decide (t = claimed))

def Sql.addRecoveryPair (r : Ref) (i : Nat) : List Bytes → M Unit
  | [x,y] => Sql.addRecovery r i x y
  | _ => raise

/-- Consecutive keys of one block without its 16 trailing bytes. -/
def pieces (chunk : Bytes) : List Bytes := (List.range 32).map fun j => slice chunk (32*j) (32*j+32)

/-- The text "label-name-part" with fixed-width hexadecimal fields is one triple. -/
def keyIds (label : Nat) (names : List Nat) : List KeyId :=
  names.flatMap fun n => (List.range 32).map fun j => (label,n,j)

def Sql.missing (r : Ref) (names : List Nat) : M Bool := Sql.ask r fun d =>
  names.any fun n => (Sql.value d.chunks n).isNone

/-- Two frames, each of type bytes. -/
def twoFrames : Loose (List (Loose Bytes)) → M (List Bytes)
  | .val [.val x,.val y] => pure [x,y]
  | _ => raise

def goodName : Loose Int → Bool
  | .val i => decide (12 ≤ i ∧ i < (parentLimit : Int))
  | .other => false

def nameOf : Loose Int → Nat
  | .val i => i.toNat
  | .other => 0

/-- A tuple of 1 to 250 integers from 12 up to the name limit. -/
def blockNames : Loose (List (Loose Int)) → M (List Nat)
  | .val xs =>
    if 1 ≤ xs.length ∧ xs.length ≤ 250 ∧ xs.all goodName then pure (xs.map nameOf) else raise
  | .other => raise

/-- The caller's position equals the outstanding one. -/
def samePosition (p : Loose Position) (s : Option Spot) : M Spot :=
  match p, s with
  | .val p, some s =>
    if p = ⟨.val s.session,.val s.generation,.val s.name⟩ then pure s else raise
  | _, _ => raise

def nextLabel (r : Ref) : M Nat := do
  let l ← attr r Handle.label
  if l + 1 < 18446744073709551616 then pure (l+1) else raise

def serialOf : Loose Request → Nat
  | .val r => match r.serial with
    | .val i => i.toNat
    | .other => 0
  | .other => 0

inductive Recovered where
  | ack (frame : Bytes)
  | frames (first second : Bytes)
deriving DecidableEq

/-- A closed connection refuses every later statement. Its handle keeps nothing. -/
def closeHandle (r : Ref) : M Unit := setAttr r fun _ => .blank

def clearControl : M Unit := do
  let a ← self? Control.a
  closeHandle a
  let b ← self? Control.b
  closeHandle b

def Policy.create (pair client purpose label : Nat) (pins marks : Nat × Nat) : M Nat :=
  transaction .policy do
    let initial ← token
    access fun w =>
      if w.policy.isNone then
        some ((),{w with policy := some ⟨pair,client,purpose,0,0,false,label,pins.1,pins.2,
          marks.1,marks.2,pair,initial⟩})
      else none
    pure initial

/-- INSERT INTO ranges. The primary key is the pair. -/
def Site.addRange (row : SiteRow) : M Unit := access fun w =>
  if w.site.isNone then some ((),{w with site := some row}) else none

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
