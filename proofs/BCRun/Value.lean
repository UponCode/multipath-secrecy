import HostStore
import PyBC.Gen.Table

set_option autoImplicit false

/-!
Python values, the heap and the state of the run of the captured bytecode.

Values are those of `PyBC.Val` over the objects `Obj`. Numbers, byte strings and the strings of the
program are real: an `int` is an `int`, a session label is eight bytes, `None` is `None`. Objects
that Python never changes are kept by value (tuples, instances of frozen dataclasses, paths,
exceptions, functions); objects that can change are heap cells (lists, sets, dictionaries, instances
of ordinary classes, connections, cursors, iterators, variables of closures).

Two kinds of strings are not known by their text, because `World` does not record it:
* `named site n` is the string with number `n` in the numbering of strings that `World` and
  `Env.tokens` use: random tokens, client and purpose names, store identities. Number 0 is the empty
  string. `site` says that the string begins with `site-`. Two named strings are equal if their
  numbers are equal.
* `pathStr p` is the text of the path `p`. The place of the root directory is not specified.

`foreign` is an object of a type that the program does not know, for arguments of a wrong type.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Store Device long number)

abbrev HEnv := Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Env

/-- The files of the model. -/
inductive Place
  | root | policy | site
  | store (r : Ref) (staged : Bool)
  | anchor (r : Ref) (staged : Bool)
deriving DecidableEq, Repr

/-- Classes. `other` is the class of `foreign`. -/
inductive Cls
  | other | NoneType | type | int | bool | str | bytes | tuple | list | set | dict | function
  | BaseException | Exception | GeneratorExit
  | ValueError | TypeError | RuntimeError | LookupError | IndexError | KeyError | AttributeError
  | OverflowError | NameError | OSError | PermissionError | FileExistsError | FileNotFoundError
  | SqlError | SqlOperational | SqlIntegrity | SqlProgramming
  | SessionLimit | SessionClosed | NotReady
  | Profile | Material | RoundFrames | StreamPosition | Fence | LocalRequest | LocalBatch | Request
  | Core | Store | Controller | ToeplitzHash | MatrixHash | Path
deriving DecidableEq, Repr

/-- The base class. -/
def Cls.base : Cls → Option Cls
  | .Exception | .GeneratorExit => some .BaseException
  | .ValueError | .TypeError | .RuntimeError | .LookupError | .AttributeError | .OverflowError
  | .NameError | .OSError | .SqlError => some .Exception
  | .IndexError | .KeyError => some .LookupError
  | .PermissionError | .FileExistsError | .FileNotFoundError => some .OSError
  | .SqlOperational | .SqlIntegrity | .SqlProgramming => some .SqlError
  | .SessionLimit | .SessionClosed | .NotReady => some .RuntimeError
  | .bool => some .int
  | _ => none

/-- `issubclass`. No chain of base classes is longer than four. -/
def Cls.under (c d : Cls) : Bool :=
  let up (o : Option Cls) : Option Cls := o.bind Cls.base
  c = d || c.base = some d || up c.base = some d || up (up c.base) = some d ||
    up (up (up c.base)) = some d

/-- Built-in functions, functions of the standard library, and the functions of the project whose
text `scripts/host_table.py` freezes (`LOCKED`). -/
inductive Hlp
  | len | any | all | isinstance | sorted | min | max | range | zip | closing
  | fromBytes | compareDigest | sha256 | tokenHex | tokenBytes | connect | abspath
  | transaction | files | count | ids | anchorId | anchorText | readMark | publishMark
  | writeDurably | moveOnce | staged | peek | xorBytes | receiptCut | receiptParts | receiptTags
  | openSite | location
  | receiveAction | answerAction | fenceFloor | atLeast | batchOk | mayPublish
  | row | record | tables | whole | heldSecret | seedKeys | sends | ticket | result | inventory
  | closeEndpoint | closeCore
deriving DecidableEq, Repr

/-- Methods of built-in objects. -/
inductive Mth
  | execute | executemany | fetchone | close
  | hex | toBytes | join | startswith | strip
  | append | extend | get | pop | clear
  | open_ | exists_ | unlink | mkdir | resolve | asUri | samefile
  | tag | digest
deriving DecidableEq, Repr

/-- Objects. `V` below is `PyBC.Val Obj`. -/
inductive Obj
  | foreign
  /-- the integer `-(n+1)` -/
  | neg (n : Nat)
  | named (site : Bool) (n : Nat)
  | pathStr (p : Place)
  /-- a string that depends on the text of an exception of a library or on the place of the root directory; only
  exceptions carry it -/
  | message
  /-- `path.as_uri()`, and with `?mode=rw` appended -/
  | uri (p : Place) (rw : Bool)
  /-- `_anchor_text(identity, mark)` -/
  | anchorText (identity mark : Nat)
  | cls (c : Cls)
  | mod (x : Name)
  | hlp (h : Hlp)
  | mth (m : Mth)
  | fn (f : Fn)
  /-- the function `f` itself, under the decorator `_guard`: the global name denotes `guarded`, whose cell `operation` holds this -/
  | raw (f : Fn)
  /-- a closure cell that was made when the module was imported and that nobody sets again, with its value -/
  | fixed (v : Val Obj)
  /-- a bound method that was not called at once -/
  | bound (f : Fn) (self : Val Obj)
  /-- a function made from nested code object `i` of `f` -/
  | inner (f : Fn) (i : Nat) (cells defaults : List (Val Obj))
  /-- a generator from a generator expression, not started; `it` is its first iterator -/
  | gen (f : Fn) (i : Nat) (cells : List (Val Obj)) (it : Val Obj)
  /-- the context manager that a call of a function with `@contextmanager` gives, not started -/
  | manager (f : Fn) (args : List (Val Obj))
  | txn (conn : Nat)
  | closing (x : Val Obj)
  | newFile
  /-- instance of a frozen dataclass; the fields in the order of the class -/
  | inst (c : Cls) (fields : List (Val Obj))
  | exc (c : Cls) (args : List (Val Obj))
  | ref (i : Nat)
  | path (p : Place)
  /-- `ToeplitzHash(key, size, width)` -/
  | hash (key : Bytes) (size width : Nat)
  /-- `PILOT_6` -/
  | pilot6
  /-- any other profile -/
  | profile
  /-- `hashlib.sha256(x)` and its digest: used as an opaque value only -/
  | digest (x : Bytes) (done : Bool)
  /-- `receipt_parts(PILOT_6, issuer, old, new, secret)` -/
  | parts (issuer : Role) (old new : Bytes) (secret : Bytes)
  /-- something that `World` does not record -/
  | unknown
  /-- bound `__exit__` methods -/
  | exitTxn (conn : Nat)
  | exitClosing (x : Val Obj)
  | exitCore (x : Val Obj)
  | exitFile
  /-- for `manager f args` entered in the snapshot number `k`, with `j` snapshots at the `yield` -/
  | exitManager (f : Fn) (args : List (Val Obj)) (k j : Nat)
  /-- what a primitive gives when the run has stopped -/
  | halt

abbrev V := Val Obj

/-- The result of a primitive. -/
abbrev Res (S : Type) := Except V V × S

/-! ### Bytes, text and numbers -/

/-- The number of a byte string in `PyBC.Const`: byte 1, then the bytes, big endian. -/
def encB (b : Bytes) : Nat := b.foldl (fun n x => n * 256 + x.toNat) 1

def decGo : Nat → Nat → Bytes → Bytes
  | 0, _, acc => acc
  | f + 1, n, acc => if n ≤ 1 then acc else decGo f (n / 256) (UInt8.ofNat n :: acc)

def decB (n : Nat) : Bytes := decGo n n []

def nat (n : Nat) : V := .lit (.int n)
def bytesV (b : Bytes) : V := .lit (.bytes (encB b))
/-- Text is ASCII here, one byte for a character. -/
def textV (b : Bytes) : V := .lit (.str (encB b))
def strV (n : Name) : V := .lit (.str n)
def boolV (b : Bool) : V := .lit (.bool b)
def noneV : V := .lit .none
def clsV (c : Cls) : V := .obj (.cls c)
def namedV (n : Nat) : V := .obj (.named false n)
def siteV (n : Nat) : V := .obj (.named true n)

def intV : Int → V
  | .ofNat n => .lit (.int n)
  | .negSucc n => .obj (.neg n)

/-- The value of an `int`, `bool` included. -/
def intOf : V → Option Int
  | .lit (.int n) => some n
  | .lit (.bool b) => some b.toNat
  | .obj (.neg n) => some (.negSucc n)
  | _ => none

def bytesOf : V → Option Bytes
  | .lit (.bytes n) => some (decB n)
  | _ => none

def textOf : V → Option Bytes
  | .lit (.str n) => some (decB n)
  | _ => none

/-- `n.to_bytes(8, "big")` for a session label; a number from `2^64` on, which no label is, gives
its shortest text, which is longer than eight bytes. -/
def labelBytes (n : Nat) : Bytes :=
  if n < 18446744073709551616 then long n else decGo (n + 1) (n + 256 ^ (n.log2 / 8 + 1)) []

def labelV (n : Nat) : V := bytesV (labelBytes n)

/-- The label of an eight-byte string. -/
def labelOf (v : V) : Option Nat :=
  match bytesOf v with
  | some b => if b.length = 8 then some (number b) else none
  | none => none

def roleV : Role → V
  | .alice => strV n!"alice"
  | .bob => strV n!"bob"

def roleOf : V → Option Role
  | .lit (.str n) => if n = n!"alice" then some .alice else if n = n!"bob" then some .bob else none
  | _ => none

/-- One hexadecimal digit, lower case. -/
def hexDigit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48 + n else 87 + n)
def hexText (b : Bytes) : Bytes := b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]

def hexGo : Nat → Nat → Bytes → Bytes
  | 0, _, acc => acc
  | f + 1, n, acc => if n = 0 then acc else hexGo f (n / 16) (hexDigit (n % 16) :: acc)

/-- `"%0{w}x" % n` for `w > 0`. -/
def hexPad (w n : Nat) : Bytes :=
  let d := hexGo n n []
  List.replicate (w - d.length) 48 ++ d

/-! ### Heap -/

/-- A map with number keys: the key 0 at the root, odd keys left, even keys right. -/
inductive Tree (α : Type)
  | nil
  | node (v : Option α) (l r : Tree α)

namespace Tree
variable {α : Type}

def get : Tree α → Nat → Option α
  | nil, _ => none
  | node v l r, i => if i = 0 then v else if i % 2 = 1 then l.get (i / 2) else r.get (i / 2 - 1)

def parts : Tree α → Option α × Tree α × Tree α
  | nil => (none, nil, nil)
  | node v l r => (v, l, r)

def set (t : Tree α) (i : Nat) (x : α) : Tree α :=
  if i = 0 then node (some x) t.parts.2.1 t.parts.2.2
  else if i % 2 = 1 then node t.parts.1 (t.parts.2.1.set (i / 2) x) t.parts.2.2
  else node t.parts.1 t.parts.2.1 (t.parts.2.2.set (i / 2 - 1) x)
termination_by i
decreasing_by all_goals omega

theorem get_set (t : Tree α) (i j : Nat) (x : α) :
    (t.set i x).get j = if j = i then some x else t.get j := by
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    rw [set]
    have hp : ∀ k, t.get k = if k = 0 then t.parts.1 else
        if k % 2 = 1 then t.parts.2.1.get (k / 2) else t.parts.2.2.get (k / 2 - 1) := by
      intro k; cases t <;> simp [get, parts]
    rw [hp j]
    split
    · next h => subst h; by_cases hj : j = 0 <;> simp [get, hj]
    · next h =>
      split
      · next h1 =>
        simp only [get]
        by_cases hj : j = 0
        · have : j ≠ i := by omega
          simp [hj, show (0 : Nat) ≠ i by omega]
        · by_cases hj1 : j % 2 = 1
          · simp only [hj, hj1, ite_false, ite_true, ih (i / 2) (by omega)]
            by_cases e : j = i
            · subst e; simp
            · simp [e, show j / 2 ≠ i / 2 by omega]
          · simp [hj, hj1, show j ≠ i by omega]
      · next h1 =>
        simp only [get]
        by_cases hj : j = 0
        · simp [hj, show (0 : Nat) ≠ i by omega]
        · by_cases hj1 : j % 2 = 1
          · simp [hj, hj1, show j ≠ i by omega]
          · simp only [hj, hj1, ite_false, ih (i / 2 - 1) (by omega)]
            by_cases e : j = i
            · subst e; simp
            · simp [e, show j / 2 - 1 ≠ i / 2 - 1 by omega]

@[simp] theorem get_set_same (t : Tree α) (i : Nat) (x : α) : (t.set i x).get i = some x := by
  simp [get_set]

theorem get_set_other (t : Tree α) (i j : Nat) (x : α) (h : j ≠ i) :
    (t.set i x).get j = t.get j := by simp [get_set, h]

end Tree

/-- Objects that can change. -/
inductive Cell
  | list (vs : List V)
  | set (vs : List V)
  | dict (kvs : List (V × V))
  /-- instance of an ordinary class with its attributes -/
  | inst (c : Cls) (attrs : List (Name × V))
  /-- database connection; `changes` is `total_changes` -/
  | conn (db : Part) (opened : Bool) (changes : Nat)
  /-- rows not fetched yet and `rowcount` -/
  | cursor (rows : List V) (count : V)
  /-- iterator over known values -/
  | iter (vs : List V)
  /-- iterator over the list in cell `i`, at position `pos` -/
  | iterList (i pos : Nat)
  /-- variable shared with a nested function -/
  | var (v : Option V)

/-! ### State -/

/-- Why a run has no meaning. None of these is an outcome of Python. -/
inductive Wrong
  /-- the primitive `what` got something it has no contract for; `x` is a name that helps to find it -/
  | noMeaning (what : String) (x : Name)
  /-- the calls are nested deeper than allowed -/
  | depth
  /-- a function does not end (`call`), or needs more steps than its fuel (`callF`) -/
  | diverges
deriving Repr

/-- `live`: the process runs. `idle`: a generator is left; its frame is run to its end without any
effect. `dead`: the process was lost. `wrong`: the run has no meaning. In every mode but `live` the
primitives do nothing and raise. -/
inductive Mode
  | live | idle | dead
  | wrong (w : Wrong)

structure Snap where
  env : HEnv
  world : World
  heap : Tree Cell
  /-- the first address not in use -/
  next : Nat
  /-- open transactions, the last one first: connection, database, `World` at its beginning -/
  txns : List (Nat × Part × World)
  /-- values that the running generator has produced, the last one first -/
  out : List V
  mode : Mode

/-- `saves` are the states in which generators were entered, the last one first. The end of a `with`
block over a generator needs the state at its beginning. -/
structure St extends Snap where
  saves : List Snap

def Mode.isLive : Mode → Bool
  | .live => true
  | _ => false

def Mode.isDead : Mode → Bool
  | .dead => true
  | _ => false

/-- The process was lost. -/
def St.dead (s : St) : Bool := s.mode.isDead

/-- The reason if the run has no meaning. No primitive and no call takes it back (`sticky` in `BCRun.Keep`). -/
def St.wrong (s : St) : Option Wrong :=
  match s.mode with
  | .wrong w => some w
  | _ => none

namespace St

def setMode (s : St) (m : Mode) : St := {s with mode := m}
def setEnv (s : St) (e : HEnv) : St := {s with env := e}
def setWorld (s : St) (w : World) : St := {s with world := w}
def setCell (s : St) (i : Nat) (c : Cell) : St := {s with heap := s.heap.set i c}
def setTxns (s : St) (t : List (Nat × Part × World)) : St := {s with txns := t}
def setOut (s : St) (o : List V) : St := {s with out := o}
def cell (s : St) (i : Nat) : Option Cell := s.heap.get i
/-- Put a new object at the first free address, `s.next`. -/
def alloc (s : St) (c : Cell) : St := {s with heap := s.heap.set s.next c, next := s.next + 1}

/-- Every open transaction is rolled back and nothing runs any more. -/
def die (s : St) : St :=
  {s with
    mode := .dead
    txns := []
    world := s.txns.foldl (fun w t => t.2.1.restore t.2.2 w) s.world}

end St

def haltV : V := .obj .halt
def excV (c : Cls) : V := .obj (.exc c [])

/-- `raise c(...)` inside a primitive. -/
def throwC {A : Type} (c : Cls) (s : St) : Except V A × St := (.error (excV c), s)

/-- The primitive has no meaning for these arguments. -/
def odd {A : Type} (what : String) (s : St) (x : Name := 0) : Except V A × St :=
  (.error haltV, s.setMode (.wrong (.noMeaning what x)))

/-- A new heap object as a value. -/
def new (c : Cell) (s : St) : Res St := (.ok (.obj (.ref s.next)), s.alloc c)

/-- Nothing happens unless the process runs. -/
def gate {A : Type} (k : St → Except V A × St) (s : St) : Except V A × St :=
  match s.mode with
  | .live => k s
  | _ => (.error haltV, s)

end BCRun
