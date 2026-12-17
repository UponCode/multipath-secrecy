import StreamReturn

set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Execution model for the registered Python controller. It fixes what is trusted:
the interpreter, SQLite, the file system and the byte functions. A storage
operation can be refused before its effect, report an error after its effect, or
be the last thing the process does. A database transaction is all or nothing.
The application methods themselves are not trusted. They are translated from
their Python syntax in HostSource.lean.

Outside this model: several live controllers at once, outside writers, restored
or cloned files, a COMMIT that reports success and is later lost, and
exceptions delivered asynchronously by signals.
-/

abbrev Bytes := List UInt8
abbrev Table := List (Nat × Bytes)

inductive Fault where
  | none | refuse | late | die | dieLate
deriving DecidableEq

/-- Everything the surroundings supply. Samples and tokens are arbitrary values:
no distribution and no freshness is assumed here. -/
structure Env where
  faults : List Fault
  coins : List Bytes
  tokens : List Nat
  choices : List Bool

inductive Role where | alice | bob
deriving DecidableEq, Repr

def Role.other : Role → Role
  | .alice => .bob
  | .bob => .alice

/-- The files of one device in one epoch, and the handle opened on them. -/
structure Ref where
  role : Role
  index : Nat
deriving DecidableEq, Repr

structure Material where
  chunk : Bytes
  ack : Bytes
  first : Bytes
  second : Bytes
deriving DecidableEq

/-- Receipt check that a new sender store waits for. -/
structure Opening where
  key : Bytes
  masks : Bytes
  old : Nat
  left : Nat
deriving DecidableEq

/-- The recorded handoff of a closed store. -/
structure Handover where
  issuer : Bool
  next : Nat
  document : Bytes
  place : Ref
deriving DecidableEq

/-- Protocol content of one store. -/
structure Device where
  label : Nat
  depth : Nat
  roundKey : Bytes
  dataKey : Bytes
  masks : Table
  chunks : Table
  startCap : Nat
  checkCap : Nat
  answerCap : Nat
  sessionCap : Nat
  starts : Nat
  checks : Nat
  answers : Nat
  outstanding : Nat
  floor : Nat
  phase : Nat
  closed : Bool
  locked : Bool
  abandoned : Bool
  released : Nat
  recovery : List (Nat × Bytes × Bytes)
  opening : Option Opening
  record : Option Handover
deriving DecidableEq

structure Store where
  role : Role
  dev : Device
  mark : Nat
  generation : Nat
  identity : Nat
  intent : Option Ref
deriving DecidableEq

structure Handle where
  role : Role
  label : Nat
  depth : Nat
  roundKey : Bytes
  dataKey : Bytes
  startCap : Nat
  sessionCap : Nat
  generation : Nat
  mark : Nat
  identity : Nat
  closed : Bool
  locked : Bool
  abandoned : Bool
  pending : List (Nat × Material)

structure Policy where
  pair : Nat
  client : Nat
  purpose : Nat
  epoch : Nat
  serial : Nat
  revoked : Bool
  label : Nat
  left : Nat
  right : Nat
  sender : Nat
  receiver : Nat
  prior : Nat
  pending : Nat
deriving DecidableEq

/-- The registry row of one pair and its spent rows. Other rows are not read
after the reservation. Owner 0 is NULL. -/
structure SiteRow where
  pair : Nat
  low : Nat
  high : Nat
  epoch : Nat
  serial : Nat
  sender : Nat
  receiver : Nat
  revoked : Bool
  owner : Nat
  stamp : Nat
  spent : List (Nat × Nat)
deriving DecidableEq

structure Control where
  pair : Nat
  label : Nat
  depth : Nat
  owner : Nat
  stamp : Nat
  disabled : Bool
  a : Ref
  b : Ref

/-- A store file without its committed transaction is `some none`. An anchor
file with incomplete text is (0,0). No store has identity 0. -/
structure World where
  store : Ref → Option Store
  anchor : Ref → Option (Nat × Nat)
  staged : Ref → Option (Option Store)
  stagedAnchor : Ref → Option (Nat × Nat)
  handle : Ref → Handle
  policy : Option Policy
  site : Option SiteRow
  ctl : Control

def Handle.blank : Handle := ⟨.alice,0,0,[],[],0,0,0,0,0,false,false,false,[]⟩

/-- A lost process leaves the files and no memory. Every command that ends this
way is followed by it. -/
def World.lost (w : World) : World := {w with handle := fun _ => .blank}

def put {β : Type} (f : Ref → β) (r : Ref) (v : β) : Ref → β := fun q => if q = r then v else f q

@[simp] theorem put_same {β : Type} (f : Ref → β) (r : Ref) (v : β) : put f r v r = v := by
  simp [put]

theorem put_other {β : Type} (f : Ref → β) (r q : Ref) (v : β) (h : q ≠ r) :
    put f r v q = f q := by simp [put,h]

@[simp] theorem put_put {β : Type} (f : Ref → β) (r : Ref) (u v : β) :
    put (put f r u) r v = put f r v := by
  funext q; by_cases h : q = r <;> simp [put,h]

@[simp] theorem put_self {β : Type} (f : Ref → β) (r : Ref) : put f r (f r) = f := by
  funext q; by_cases h : q = r <;> simp [put,h]

inductive Res (α : Type) where
  | ok (value : α)
  | raised
  | died

def M (α : Type) := Env → World → Res α × Env × World

instance : Monad M where
  pure a := fun e w => (.ok a,e,w)
  bind m f := fun e w =>
    match m e w with
    | (.ok a,e,w) => f a e w
    | (.raised,e,w) => (.raised,e,w)
    | (.died,e,w) => (.died,e,w)

def raise {α : Type} : M α := fun e w => (.raised,e,w)

def Env.fault (e : Env) : Fault × Env := (e.faults.headD .none,{e with faults := e.faults.tail})

/-- A storage operation that reads, or that changes a database inside an open
transaction. None is a constraint violation or a missing row. -/
def access {α : Type} (f : World → Option (α × World)) : M α := fun e w =>
  match e.fault with
  | (.none,e) =>
    match f w with
    | some (a,v) => (.ok a,e,v)
    | none => (.raised,e,w)
  | (.refuse,e) | (.late,e) => (.raised,e,w)
  | (.die,e) | (.dieLate,e) => (.died,e,w)

def look {α : Type} (f : World → α) : M α := access fun w => some (f w,w)
def find {α : Type} (f : World → Option α) : M α := access fun w => (f w).map (·,w)

/-- A durable file operation outside a transaction. -/
def durable (f : World → World) : M Unit := fun e w =>
  match e.fault with
  | (.none,e) => (.ok (),e,f w)
  | (.refuse,e) => (.raised,e,w)
  | (.late,e) => (.raised,e,f w)
  | (.die,e) => (.died,e,w)
  | (.dieLate,e) => (.died,e,f w)

/-- Process memory. No fault: losing the process later has the same effect. -/
def memory {α : Type} (f : World → α × World) : M α := fun e w => let (a,v) := f w; (.ok a,e,v)

def coin : M Bytes := fun e w =>
  match e.coins with
  | [] => (.raised,e,w)
  | c :: cs => (.ok c,{e with coins := cs},w)

/-- A random token is never the empty string, which is written 0. -/
def token : M Nat := fun e w =>
  match e.tokens with
  | [] => (.raised,e,w)
  | t :: ts => (.ok (t+1),{e with tokens := ts},w)

/-- An unspecified condition. Either answer is allowed. -/
def choice : M Bool := fun e w => (.ok (e.choices.headD false),{e with choices := e.choices.tail},w)

inductive Part where
  | store (r : Ref) | staged (r : Ref) | policy | site

/-- Put back one database as it was in w. The rest of v stays. -/
def Part.restore (p : Part) (w v : World) : World :=
  match p with
  | .store r => {v with store := put v.store r (w.store r)}
  | .staged r => {v with staged := put v.staged r (w.staged r)}
  | .policy => {v with policy := w.policy}
  | .site => {v with site := w.site}

/-- BEGIN IMMEDIATE, the body, COMMIT, and ROLLBACK on every exception. -/
def transaction {α : Type} (p : Part) (body : M α) : M α := fun e w =>
  match e.fault with
  | (.none,e) =>
    match body e w with
    | (.ok a,e,v) =>
      match e.fault with
      | (.none,e) => (.ok a,e,v)
      | (.refuse,e) => (.raised,e,p.restore w v)
      | (.late,e) => (.raised,e,v)
      | (.die,e) => (.died,e,p.restore w v)
      | (.dieLate,e) => (.died,e,v)
    | (.raised,e,v) => (.raised,e,p.restore w v)
    | (.died,e,v) => (.died,e,p.restore w v)
  | (.refuse,e) | (.late,e) => (.raised,e,w)
  | (.die,e) | (.dieLate,e) => (.died,e,w)

/-- try: body, except BaseException: handler, raise. -/
def cleanup {α : Type} (body : M α) (handler : M Unit) : M α := fun e w =>
  match body e w with
  | (.raised,e,v) =>
    match handler e v with
    | (.ok _,e,u) | (.raised,e,u) => (.raised,e,u)
    | (.died,e,u) => (.died,e,u)
  | z => z

/-- try: body, except Exception. True when the body completed. -/
def attempt (body : M Unit) : M Bool := fun e w =>
  match body e w with
  | (.ok _,e,v) => (.ok true,e,v)
  | (.raised,e,v) => (.ok false,e,v)
  | (.died,e,v) => (.died,e,v)

def each {α σ : Type} (f : σ → α → M σ) : σ → List α → M σ
  | s, [] => pure s
  | s, x :: xs => do let t ← f s x; each f t xs

/-- A caller argument that may have an unexpected Python type. -/
inductive Loose (α : Type) where
  | val (a : α)
  | other
deriving DecidableEq

def Loose.bad {α : Type} : Loose α → Bool
  | .val _ => false
  | .other => true

def Loose.is {α : Type} [DecidableEq α] (x : Loose α) (a : α) : Bool := decide (x = .val a)

structure Request where
  pair : Loose Nat
  client : Loose Nat
  purpose : Loose Nat
  epoch : Loose Int
  serial : Loose Int
deriving DecidableEq

structure Position where
  session : Loose Nat
  generation : Loose Int
  name : Loose Int
deriving DecidableEq

/-- Byte functions of the profile. Only their determinism is used. -/
structure Crypto where
  roundTag : Bytes → Bytes → Bytes → Bytes
  ticket : Role → Bytes → Nat → Nat → List Nat → Nat → Bytes → Bytes
  secret : Bytes → Bytes
  receiptKey : Bytes → Bytes
  receiptMasks : Bytes → Bytes
  receipt : Role → Bytes → Bytes → Nat → Nat → Bytes → Bytes

def xorBytes (x y : Bytes) : Bytes := List.zipWith (· ^^^ ·) x y

def number (b : Bytes) : Nat := b.foldl (fun n x => 256*n + x.toNat) 0

def word (n : Nat) : Bytes := (List.range 4).map fun i => UInt8.ofNat (n / 256^(3-i))

abbrev KeyId := Returns.KeyId

structure Batch where
  label : Nat
  generation : Nat
  names : List Nat
  identifiers : List KeyId
  keys : List Bytes
deriving DecidableEq

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
