import BCRun.Sql

set_option autoImplicit false

/-!
Primitive operations that run no captured code: truth, equality, arithmetic, containers,
attributes, files, connections, and the functions of the project outside the 81 whose text
`scripts/host_table.py` freezes.

Every operation on a disk takes one decision of `Env.faults`: `refuse` raises before the effect,
`late` raises after it, `die` and `dieLate` end the process before or after it. Operations on memory
take none. `World` is the disk.
-/
namespace BCRun
open PyBC PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host
  (World Ref Role Fault Bytes Part Crypto Store Device number dictGet put xorBytes)

/-! ### Values -/

def constEq : Const → Const → Bool
  | .none, .none => true
  | .bool a, .bool b => a = b
  | .int a, .int b => a = b
  | .bool a, .int b => a.toNat = b
  | .int a, .bool b => a = b.toNat
  | .str a, .str b => a = b
  | .bytes a, .bytes b => a = b
  | _, _ => false

mutual
/-- `a == b`; `none` if a part of it is not known. -/
def eqV : V → V → Option Bool
  | .lit a, .lit b => some (constEq a b)
  | .tup as, .tup bs => eqVs as bs
  | .obj (.inst c as), .obj (.inst d bs) => if c = d then eqVs as bs else some false
  | .obj (.neg a), .obj (.neg b) => some (a = b)
  | .obj (.named _ a), .obj (.named _ b) => some (a = b)
  | .obj (.pathStr a), .obj (.pathStr b) => some (a = b)
  | .obj (.path a), .obj (.path b) => some (a = b)
  | .obj .pilot6, .obj .pilot6 => some true
  | .obj .pilot6, .obj .profile => some false
  | .obj .profile, .obj .pilot6 => some false
  | .lit .none, .tup _ | .tup _, .lit .none => some false
  | .lit .none, .obj (.inst _ _) | .obj (.inst _ _), .lit .none => some false
  | .lit .none, .obj (.named _ _) | .obj (.named _ _), .lit .none => some false
  | .lit (.int _), .obj (.neg _) | .obj (.neg _), .lit (.int _) => some false
  | _, _ => none
def eqVs : List V → List V → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match eqV a b with
    | some true => eqVs as bs
    | r => r
  | _, _ => some false
end

/-- `==` with the contents of lists. -/
def eqTop (s : St) (a b : V) : Option Bool :=
  match a, b with
  | .obj (.ref i), .obj (.ref j) =>
    match s.cell i, s.cell j with
    | some (.list as), some (.list bs) => eqVs as bs
    | _, _ => none
  | a, b => eqV a b

/-- `bool(v)`. -/
def truthV (s : St) : V → Option Bool
  | .lit .none => some false
  | .lit (.bool b) => some b
  | .lit (.int n) => some (n ≠ 0)
  | .lit (.str n) | .lit (.bytes n) => some (n ≠ 1)
  | .lit _ => none
  | .tup vs => some !vs.isEmpty
  | .obj (.named _ n) => some (n ≠ 0)
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list vs) | some (.set vs) => some !vs.isEmpty
    | some (.dict kvs) => some !kvs.isEmpty
    | some (.inst _ _) => some true
    | _ => none
  | .obj (.neg _) | .obj (.inst _ _) | .obj (.exc _ _) | .obj (.path _) | .obj (.pathStr _) => some true
  | _ => none

/-- The class of a value. -/
def clsOf (s : St) : V → Cls
  | .lit .none => .NoneType
  | .lit (.bool _) => .bool
  | .lit (.int _) | .obj (.neg _) => .int
  | .lit (.str _) | .obj (.named _ _) | .obj (.pathStr _) | .obj .message | .obj (.uri _ _)
  | .obj (.anchorText _ _) => .str
  | .lit (.bytes _) | .obj (.digest _ true) => .bytes
  | .tup _ => .tuple
  | .obj (.cls _) => .type
  | .obj (.inst c _) | .obj (.exc c _) => c
  | .obj (.path _) => .Path
  | .obj .pilot6 | .obj .profile => .Profile
  | .obj (.hash _ _ _) => .ToeplitzHash
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list _) => .list
    | some (.set _) => .set
    | some (.dict _) => .dict
    | some (.inst c _) => c
    | _ => .other
  | _ => .other

/-- Every class named by an `except` or `isinstance` expression. -/
def classes : V → Option (List Cls)
  | .obj (.cls c) => some [c]
  | .tup vs => vs.mapM fun v => match v with
    | .obj (.cls c) => some c
    | _ => none
  | _ => none

/-- `a is b` where neither is `None`. The program asks this only of classes, `True` and `False`: `identity_tests` in
`scripts/bytecode_dump.py` stops if the right side of an `is` in a captured code object is anything else than one of these or `None`.
For all other values the answer here is `False`, which need not be the one of CPython. -/
def sameV : V → V → Bool
  | .obj (.cls a), .obj (.cls b) => a = b
  | .lit (.bool a), .lit (.bool b) => a = b
  | _, _ => false

/-- The elements an iteration over a container gives, without any effect. -/
def elems (s : St) : V → Option (List V)
  | .tup vs => some vs
  | .lit (.bytes n) => some ((decB n).map fun b => nat b.toNat)
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list vs) | some (.set vs) => some vs
    | some (.dict kvs) => some (kvs.map (·.1))
    | _ => none
  | _ => none

/-- All remaining elements; iterators and cursors are used up. -/
def drain (s : St) (v : V) : Option (List V × St) :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.iter vs) => some (vs, s.setCell i (.iter []))
    | some (.cursor rows n) => some (rows, s.setCell i (.cursor [] n))
    | _ => (elems s v).map (·, s)
  | v => (elems s v).map (·, s)

/-- Python's `iter`. Iterators and cursors are their own iterators. -/
def iterV (v : V) (s : St) : Res St :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.iter _) | some (.iterList _ _) | some (.cursor _ _) => (.ok v, s)
    | some (.list _) => new (.iterList i 0) s
    | _ => match elems s v with
      | some vs => new (.iter vs) s
      | none => odd "iter" s
  | v => match elems s v with
    | some vs => new (.iter vs) s
    | none => odd "iter" s

def nextV (v : V) (s : St) : Except V (Option V) × St :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.iter []) => (.ok none, s)
    | some (.iter (v :: vs)) => (.ok (some v), s.setCell i (.iter vs))
    | some (.cursor [] _) => (.ok none, s)
    | some (.cursor (v :: vs) n) => (.ok (some v), s.setCell i (.cursor vs n))
    | some (.iterList j pos) =>
      match s.cell j with
      | some (.list vs) =>
        match vs[pos]? with
        | some v => (.ok (some v), s.setCell i (.iterList j (pos + 1)))
        | none => (.ok none, s)
      | _ => odd "next" s
    | _ => odd "next" s
  | _ => odd "next" s

/-- Membership by `==`. -/
def memV (x : V) : List V → Option Bool
  | [] => some false
  | v :: vs =>
    match eqV x v with
    | some true => some true
    | some false => memV x vs
    | none => none

/-- Without repetitions, by `==`. -/
def distinct : List V → List V → Option (List V)
  | acc, [] => some acc
  | acc, v :: vs =>
    match memV v acc with
    | some true => distinct acc vs
    | some false => distinct (acc ++ [v]) vs
    | none => none

def dictFind (k : V) : List (V × V) → Option (Option V)
  | [] => some none
  | (x, v) :: kvs =>
    match eqV k x with
    | some true => some (some v)
    | some false => dictFind k kvs
    | none => none

def dictPut (k v : V) : List (V × V) → Option (List (V × V))
  | [] => some [(k, v)]
  | (x, y) :: kvs =>
    match eqV k x with
    | some true => some ((x, v) :: kvs)
    | some false => (dictPut k v kvs).map ((x, y) :: ·)
    | none => none

def dictDrop (k : V) (kvs : List (V × V)) : List (V × V) := kvs.filter fun e => eqV k e.1 != some true

def dictMake : List (V × V) → List (V × V) → Option (List (V × V))
  | acc, [] => some acc
  | acc, (k, v) :: kvs => (dictPut k v acc).bind (dictMake · kvs)

def pairUp : List V → Option (List (V × V))
  | [] => some []
  | k :: v :: vs => (pairUp vs).map ((k, v) :: ·)
  | _ => none

/-- The nonnegative numbers of a list. -/
def natsOf : List V → Option (List Nat)
  | [] => some []
  | .lit (.int n) :: vs => (natsOf vs).map (n :: ·)
  | _ => none

/-! ### Operators -/

def catText (a b : Nat) : Nat := encB (decB a ++ decB b)

/-- The text of an identifier: `"%s-%08x-%02x" % (label.hex(), n, j)`. -/
def dash : Bytes := [45]

def binaryV (o : BinOp) (a b : V) (s : St) : Res St :=
  match o, a, b with
  | .add, .tup x, .tup y => (.ok (.tup (x ++ y)), s)
  | .add, .lit (.bytes x), .lit (.bytes y) => (.ok (.lit (.bytes (catText x y))), s)
  | .add, .lit (.str x), .lit (.str y) => (.ok (.lit (.str (catText x y))), s)
  | .add, .lit (.str x), .obj (.named false n) =>
    if x = n!"site-" then (.ok (.obj (.named true n)), s) else odd "add" s x
  | .add, .lit (.str _), .obj .message => (.ok (.obj .message), s)
  | .add, .obj (.uri p false), .lit (.str x) =>
    if x = n!"?mode=rw" then (.ok (.obj (.uri p true)), s) else odd "uri" s x
  | .mod, .lit (.str t), .tup [.lit (.str h), .lit (.int n)] =>
    if t = n!"%s-%08x" then (.ok (textV (decB h ++ dash ++ hexPad 8 n)), s) else odd "format" s t
  | .mod, .lit (.str t), .obj (.pathStr _) =>
    if t = n!"this store has already rolled over, to %s; run the step again with that place" then (.ok (.obj .message), s)
    else odd "format" s t
  | .mod, .lit (.str t), .obj (.path _) =>
    if t = n!"the new store or its anchor already exists: %s" ∨ t = n!"the file at the recorded place is another store: %s"
    then (.ok (.obj .message), s) else odd "format" s t
  | .mod, .lit (.str t), .lit (.int _) =>
    if t = n!"a receipt of this profile has %d bytes" then (.ok (.obj .message), s) else odd "format" s t
  | .div, .obj (.path .root), .lit (.str x) =>
    if x = n!"policy.sqlite" then (.ok (.obj (.path .policy)), s) else odd "path" s x
  | o, a, b =>
    match intOf a, intOf b with
    | some x, some y =>
      match o with
      | .add => (.ok (intV (x + y)), s)
      | .sub => (.ok (intV (x - y)), s)
      | .mult => (.ok (intV (x * y)), s)
      | .floordiv =>
        if y = 0 then odd "divide by zero" s else (.ok (intV (x.fdiv y)), s)
      | _ => odd "operator" s
    | _, _ => odd "operands" s

def lexLess : Bytes → Bytes → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => if a = b then lexLess as bs else a < b

def compareV (o : CmpOp) (a b : V) (s : St) : Res St :=
  match o with
  | .eq =>
    match eqTop s a b with
    | some r => (.ok (boolV r), s)
    | none => odd "==" s
  | .ne =>
    match eqTop s a b with
    | some r => (.ok (boolV !r), s)
    | none => odd "!=" s
  | o =>
    match intOf a, intOf b with
    | some x, some y =>
      match o with
      | .lt => (.ok (boolV (x < y)), s)
      | .le => (.ok (boolV (x ≤ y)), s)
      | .gt => (.ok (boolV (y < x)), s)
      | .ge => (.ok (boolV (y ≤ x)), s)
      | _ => odd "compare" s
    | _, _ =>
      match o, a, b with
      | .gt, .lit (.bytes x), .lit (.bytes y) => (.ok (boolV (lexLess (decB y) (decB x))), s)
      | _, _, _ => odd "compare" s

/-- `lo` and `hi` of a slice: missing or not negative. -/
def bound (d : Nat) : V → Option Nat
  | .lit .none => some d
  | .lit (.int n) => some n
  | _ => none

def cut {A : Type} (xs : List A) (i j : Nat) : List A := (xs.drop i).take (j - i)

def sliceV (v a b : V) (s : St) : Res St :=
  match v with
  | .lit (.bytes n) =>
    let x := decB n
    match bound 0 a, bound x.length b with
    | some i, some j => (.ok (bytesV (cut x i j)), s)
    | _, _ => odd "slice" s
  | .tup x =>
    match bound 0 a, bound x.length b with
    | some i, some j => (.ok (.tup (cut x i j)), s)
    | _, _ => odd "slice" s
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list x) =>
      match bound 0 a, bound x.length b with
      | some i, some j => new (.list (cut x i j)) s
      | _, _ => odd "slice" s
    | _ => odd "slice" s
  | _ => odd "slice" s

/-- The dictionaries `PROFILES`, `ROLE_CODES` and `ROLLOVER_CODES`; nothing changes them. -/
def constDicts : List (Name × List (Name × V)) :=
  [(n!"PROFILES", [(n!"IC-PILOT-1", .obj .profile), (n!"IC-PILOT-2", .obj .profile),
      (n!"IC-PILOT-3", .obj .profile), (n!"IC-PILOT-4", .obj .profile), (n!"IC-PILOT-5", .obj .profile),
      (n!"IC-PILOT-6", .obj .pilot6)]),
   (n!"ROLE_CODES", [(n!"alice", nat 1), (n!"bob", nat 2)]),
   (n!"ROLLOVER_CODES", [(n!"IC-PILOT-3", nat 3), (n!"IC-PILOT-4", nat 4), (n!"IC-PILOT-5", nat 5),
      (n!"IC-PILOT-6", nat 6)])]

def subscrV (c k : V) (s : St) : Res St :=
  let at_ (xs : List V) : Res St :=
    match k with
    | .lit (.int n) =>
      match xs[n]? with
      | some v => (.ok v, s)
      | none => throwC .IndexError s
    | _ => odd "index" s
  match c with
  | .tup xs => at_ xs
  | .lit (.bytes n) => at_ ((decB n).map fun b => nat b.toNat)
  | .obj (.ref i) =>
    match s.cell i with
    | some (.list xs) => at_ xs
    | some (.dict kvs) =>
      match dictFind k kvs with
      | some (some v) => (.ok v, s)
      | some none => throwC .KeyError s
      | none => odd "key" s
    | _ => odd "subscript" s
  | .obj (.mod x) =>
    match constDicts.lookup x, k with
    | some d, .lit (.str k) =>
      match d.lookup k with
      | some v => (.ok v, s)
      | none => throwC .KeyError s
    | _, _ => odd "subscript" s
  -- `a.offer_rotation(..)["state"]` after `hand_over` has returned `None`
  | .lit .none => throwC .TypeError s
  | _ => odd "subscript" s

def storeSubscrV (v c k : V) (s : St) : Res St :=
  match c with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.dict kvs) =>
      match dictPut k v kvs with
      | some kvs => (.ok noneV, s.setCell i (.dict kvs))
      | none => odd "key" s
    | _ => odd "store subscript" s
  | _ => odd "store subscript" s

def containsV (x c : V) (s : St) : Except V Bool × St :=
  match elems s c with
  | some vs =>
    match memV x vs with
    | some b => (.ok b, s)
    | none => odd "in" s
  | none => odd "in" s

/-- Does the exception `e` match the `except` expression `t`? -/
def excMatchV (e t : V) (s : St) : Except V Bool × St :=
  match e, classes t with
  | .obj (.exc c _), some ds => (.ok (ds.any c.under), s)
  | _, _ => odd "except" s

/-! ### Attributes -/

/-- Fields of the frozen dataclasses, in order. -/
def fieldNames : Cls → List Name
  | .Material => [n!"chunk", n!"ack", n!"first", n!"second"]
  | .RoundFrames => [n!"header", n!"routes"]
  | .StreamPosition => [n!"session", n!"generation", n!"name"]
  | .Fence => [n!"position"]
  | .LocalRequest => [n!"session", n!"generation", n!"names"]
  | .LocalBatch => [n!"request", n!"identifiers", n!"keys"]
  | .Request => [n!"pair", n!"client", n!"purpose", n!"epoch", n!"serial"]
  | _ => []

/-- The fields and properties of `PILOT_6`. -/
def pilot6Attrs : List (Name × V) :=
  [(n!"name", strV n!"IC-PILOT-6"), (n!"block", nat 1024), (n!"toeplitz", boolV true),
   (n!"veiled", boolV true), (n!"routes", nat 2), (n!"tag", nat 16), (n!"raw", nat 1088),
   (n!"data_key", nat 1040), (n!"round_key", nat 1104), (n!"seed", nat 2272), (n!"share", nat 1104),
   (n!"fresh", nat 2192)]

/-- Attributes of modules that are read or called. -/
def moduleAttrs : List ((Name × Name) × V) :=
  [((n!"hmac", n!"compare_digest"), .obj (.hlp .compareDigest)),
   ((n!"hashlib", n!"sha256"), .obj (.hlp .sha256)),
   ((n!"secrets", n!"token_hex"), .obj (.hlp .tokenHex)),
   ((n!"secrets", n!"token_bytes"), .obj (.hlp .tokenBytes)),
   ((n!"sqlite3", n!"connect"), .obj (.hlp .connect)),
   ((n!"sqlite3", n!"Error"), clsV .SqlError),
   ((n!"sqlite3", n!"IntegrityError"), clsV .SqlIntegrity),
   ((n!"os", n!"path"), .obj (.mod n!"os.path")),
   ((n!"os.path", n!"abspath"), .obj (.hlp .abspath)),
   ((n!"site_ledger", n!"witness"), .obj (.fn .witness)),
   ((n!"site_ledger", n!"reserve"), .obj (.fn .reserve)),
   ((n!"site_ledger", n!"location"), .obj (.hlp .location))]

/-- The instance attribute `a` of the object `v`. -/
def field (s : St) (v : V) (a : Name) : Option V :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.inst _ fs) => fs.lookup a
    | _ => none
  | _ => none

def setField (a : Name) (v : V) : List (Name × V) → List (Name × V)
  | [] => [(a, v)]
  | (x, y) :: fs => if x = a then (x, v) :: fs else (x, y) :: setField a v fs

def storeAttrV (a : Name) (v o : V) (s : St) : Res St :=
  match o with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.inst c fs) => (.ok noneV, s.setCell i (.inst c (setField a v fs)))
    | _ => odd "store attribute" s a
  | _ => odd "store attribute" s a

/-- Methods of the classes of the program: a captured function or a frozen one. -/
def classMethods : Cls → List (Name × Obj)
  | .Store =>
    [(n!"_anchored", .fn .Endpoint_anchored), (n!"_write_anchor", .fn .Endpoint_writeAnchor),
     (n!"_step", .fn .Endpoint_step), (n!"_kept", .fn .Endpoint_kept), (n!"_live", .fn .Endpoint_live),
     (n!"_take_mask", .fn .Endpoint_takeMask), (n!"_take_chunk", .fn .Endpoint_takeChunk),
     (n!"_grant", .fn .Endpoint_grant), (n!"_spend_start", .fn .Endpoint_spendStart),
     (n!"_released", .fn .Endpoint_released), (n!"next_parent", .fn .Endpoint_nextParent),
     (n!"start", .fn .Endpoint_start), (n!"_stream_receive", .fn .Endpoint_streamReceive),
     (n!"receive_round", .fn .Endpoint_receiveRound), (n!"_stream_answer", .fn .Endpoint_streamAnswer),
     (n!"confirm", .fn .Endpoint_confirm), (n!"_remember", .fn .Endpoint_remember),
     (n!"_sweep", .fn .Endpoint_sweep), (n!"session_limits", .fn .Endpoint_sessionLimits),
     (n!"_paths", .fn .Endpoint_paths), (n!"_new_store", .fn .Endpoint_newStore),
     (n!"_finish", .fn .Endpoint_finish), (n!"_successor", .fn .Endpoint_successor),
     (n!"_same_place", .fn .Endpoint_samePlace), (n!"hand_over", .fn .Endpoint_handOver),
     (n!"take_over", .fn .Endpoint_takeOver), (n!"open_with_receipt", .fn .Endpoint_openWithReceipt),
     (n!"_record", .hlp .record), (n!"_tables", .hlp .tables), (n!"_whole", .hlp .whole),
     (n!"_held_secret", .hlp .heldSecret), (n!"_seed_keys", .hlp .seedKeys), (n!"_sends", .hlp .sends),
     (n!"_ticket", .hlp .ticket), (n!"_result", .hlp .result), (n!"inventory", .hlp .inventory),
     (n!"close", .hlp .closeEndpoint)]
  | .Core =>
    [(n!"_side", .fn .Core_side), (n!"_transition", .fn .Core_transition),
     (n!"_rotation_allowed", .fn .Core_rotationAllowed), (n!"_stream", .fn .Core_stream),
     (n!"status", .fn .Core_status), (n!"_active", .fn .Core_active), (n!"_settled", .fn .Core_settled),
     (n!"fence", .fn .Core_fence), (n!"settle", .fn .Core_settle), (n!"issue_local", .fn .Core_issueLocal),
     (n!"fetch_local", .fn .Core_fetchLocal), (n!"prepare_rotation", .fn .Core_prepareRotation),
     (n!"resume", .fn .Core_resume), (n!"start", .fn .Core_start), (n!"receive", .fn .Core_receive),
     (n!"finish", .fn .Core_finish), (n!"offer_rotation", .fn .Core_offerRotation),
     (n!"take_rotation", .fn .Core_takeRotation), (n!"activate", .fn .Core_activate),
     (n!"close", .hlp .closeCore)]
  | .Controller =>
    [(n!"close", .fn .Controller_close), (n!"_floor", .fn .Controller_floor),
     (n!"_history", .fn .Controller_history), (n!"_stage", .fn .Controller_stage),
     (n!"_commit", .fn .Controller_commit), (n!"_publish", .fn .Controller_publish),
     (n!"revoke", .fn .Controller_revoke), (n!"_fail", .fn .Controller_fail),
     (n!"_authorize", .fn .Controller_authorize), (n!"start", .fn .Controller_start),
     (n!"receive", .fn .Controller_receive), (n!"finish", .fn .Controller_finish),
     (n!"settle", .fn .Controller_settle), (n!"recover_prefix", .fn .Controller_recoverPrefix),
     (n!"_select", .fn .Controller_select), (n!"_matches", .fn .Controller_matches),
     (n!"_agree", .fn .Controller_agree), (n!"release", .fn .Controller_release),
     (n!"offer", .fn .Controller_offer), (n!"rotate", .fn .Controller_rotate), (n!"_row", .hlp .row)]
  | _ => []

/-- Methods of built-in objects by name. -/
def builtinMethods : List (Name × Mth) :=
  [(n!"execute", .execute), (n!"executemany", .executemany), (n!"fetchone", .fetchone),
   (n!"close", .close), (n!"hex", .hex), (n!"to_bytes", .toBytes), (n!"join", .join),
   (n!"startswith", .startswith), (n!"strip", .strip), (n!"append", .append), (n!"extend", .extend),
   (n!"get", .get), (n!"pop", .pop), (n!"clear", .clear), (n!"open", .open_), (n!"exists", .exists_),
   (n!"unlink", .unlink), (n!"mkdir", .mkdir), (n!"resolve", .resolve), (n!"as_uri", .asUri),
   (n!"samefile", .samefile), (n!"tag", .tag), (n!"digest", .digest)]

def isStatic (f : Fn) : Bool :=
  match f.info.deco with
  | .staticmethod => true
  | _ => false

/-- `v.a`. -/
def attrV (a : Name) (v : V) (s : St) : Res St :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.inst c fs) =>
      match fs.lookup a with
      | some x => (.ok x, s)
      | none =>
        if c = .Store ∧ a = n!"_batch_only" then (.ok (boolV true), s)
        else if c = .Core ∧ a = n!"session" then
          -- the property `Core.session`
          match (field s v n!"_ep").bind (field s · n!"session") with
          | some x => (.ok x, s)
          | none => throwC .AttributeError s
        else
          match (classMethods c).lookup a with
          | some (.fn f) => (.ok (if isStatic f then .obj (.fn f) else .obj (.bound f v)), s)
          | _ => odd "attribute" s a
    | some (.conn _ opened n) =>
      if a = n!"total_changes" then
        if opened then (.ok (nat n), s) else throwC .SqlProgramming s
      else odd "attribute" s a
    | some (.cursor _ n) => if a = n!"rowcount" then (.ok n, s) else odd "attribute" s a
    | _ => odd "attribute" s a
  | .obj (.inst c vs) =>
    match ((fieldNames c).zip vs).lookup a with
    | some x => (.ok x, s)
    | none => odd "attribute" s a
  | .obj .pilot6 =>
    match pilot6Attrs.lookup a with
    | some x => (.ok x, s)
    | none => odd "attribute" s a
  | .obj (.mod x) =>
    match moduleAttrs.lookup (x, a) with
    | some y => (.ok y, s)
    | none => odd "attribute" s a
  | .lit .none =>
    -- `ep.start(name).routes` after `ep.start` has returned `None`
    if a = n!"routes" then throwC .AttributeError s else odd "attribute" s a
  | _ => odd "attribute" s a

/-- `v.a` in a call `v.a(...)`: the function, and `v` if it is to be passed first. -/
def methodV (a : Name) (v : V) (s : St) : Except V (V × Option V) × St :=
  let builtin : Except V (V × Option V) × St :=
    match builtinMethods.lookup a with
    | some m => (.ok (.obj (.mth m), some v), s)
    | none => odd "method" s a
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.inst c _) =>
      match (classMethods c).lookup a with
      | some (.fn f) => (.ok (.obj (.fn f), if isStatic f then none else some v), s)
      | some o => (.ok (.obj o, some v), s)
      | none => odd "method" s a
    | _ => builtin
  | .obj (.cls .Material) =>
    if a = n!"from_raw" then (.ok (.obj (.fn .fromRaw), some v), s) else odd "method" s a
  | .obj (.cls .int) =>
    if a = n!"from_bytes" then (.ok (.obj (.hlp .fromBytes), none), s) else odd "method" s a
  | .obj (.mod x) =>
    match moduleAttrs.lookup (x, a) with
    | some y => (.ok (y, none), s)
    | none => if (constDicts.lookup x).isSome then builtin else odd "method" s a
  | _ => builtin

/-- Global and built-in names. `scripts/bytecode_dump.py` checks that a name denotes the same object
in every module that uses it. -/
def globals : List (Name × V) :=
  [(n!"BaseException", clsV .BaseException), (n!"Exception", clsV .Exception),
   (n!"ValueError", clsV .ValueError), (n!"TypeError", clsV .TypeError),
   (n!"RuntimeError", clsV .RuntimeError), (n!"PermissionError", clsV .PermissionError),
   (n!"FileExistsError", clsV .FileExistsError), (n!"OSError", clsV .OSError),
   (n!"SessionLimit", clsV .SessionLimit), (n!"SessionClosed", clsV .SessionClosed),
   (n!"NotReady", clsV .NotReady),
   (n!"bool", clsV .bool), (n!"int", clsV .int), (n!"str", clsV .str), (n!"bytes", clsV .bytes),
   (n!"tuple", clsV .tuple), (n!"list", clsV .list), (n!"set", clsV .set), (n!"dict", clsV .dict),
   (n!"type", clsV .type),
   (n!"Path", clsV .Path), (n!"Core", clsV .Core), (n!"_Store", clsV .Store),
   (n!"ToeplitzHash", clsV .ToeplitzHash), (n!"MatrixHash", clsV .MatrixHash),
   (n!"Material", clsV .Material), (n!"RoundFrames", clsV .RoundFrames),
   (n!"StreamPosition", clsV .StreamPosition), (n!"Fence", clsV .Fence),
   (n!"LocalRequest", clsV .LocalRequest), (n!"LocalBatch", clsV .LocalBatch),
   (n!"Request", clsV .Request),
   (n!"len", .obj (.hlp .len)), (n!"any", .obj (.hlp .any)), (n!"all", .obj (.hlp .all)),
   (n!"isinstance", .obj (.hlp .isinstance)), (n!"sorted", .obj (.hlp .sorted)),
   (n!"min", .obj (.hlp .min)), (n!"max", .obj (.hlp .max)), (n!"range", .obj (.hlp .range)),
   (n!"zip", .obj (.hlp .zip)), (n!"closing", .obj (.hlp .closing)),
   (n!"hashlib", .obj (.mod n!"hashlib")), (n!"hmac", .obj (.mod n!"hmac")),
   (n!"os", .obj (.mod n!"os")), (n!"secrets", .obj (.mod n!"secrets")),
   (n!"sqlite3", .obj (.mod n!"sqlite3")), (n!"site_ledger", .obj (.mod n!"site_ledger")),
   (n!"FIRST_ROOT", nat 8), (n!"PARENT_LIMIT", nat 2147483648), (n!"ID_LIMIT", nat 4294967296),
   (n!"GRANT_NAMES", nat 250), (n!"KEY_BYTES", nat 32), (n!"WIDTH", nat 32),
   (n!"MAX_COUNT", nat 9223372036854775807), (n!"RECEIPT_ATTEMPTS", nat 8),
   (n!"ROTATION_BLOCKS", nat 4), (n!"CONTROL_VERSION", nat 2), (n!"PURPOSE_TICKET", nat 5),
   (n!"CONTROL_PREFIX", .lit (.bytes n!"IC-CTL")), (n!"PILOT_6", .obj .pilot6),
   (n!"PILOT_1", .obj .profile), (n!"PROFILES", .obj (.mod n!"PROFILES")),
   (n!"ROLE_CODES", .obj (.mod n!"ROLE_CODES")), (n!"ROLLOVER_CODES", .obj (.mod n!"ROLLOVER_CODES")),
   (n!"_files", .obj (.hlp .files)), (n!"_count", .obj (.hlp .count)), (n!"_ids", .obj (.hlp .ids)),
   (n!"_open", .obj (.hlp .openSite)), (n!"_anchor_id", .obj (.hlp .anchorId)),
   (n!"_anchor_text", .obj (.hlp .anchorText)), (n!"_read_mark", .obj (.hlp .readMark)),
   (n!"_publish_mark", .obj (.hlp .publishMark)), (n!"write_durably", .obj (.hlp .writeDurably)),
   (n!"move_once", .obj (.hlp .moveOnce)), (n!"staged", .obj (.hlp .staged)),
   (n!"peek", .obj (.hlp .peek)), (n!"xor_bytes", .obj (.hlp .xorBytes)),
   (n!"receipt_cut", .obj (.hlp .receiptCut)), (n!"receipt_parts", .obj (.hlp .receiptParts)),
   (n!"receipt_tags", .obj (.hlp .receiptTags)), (n!"transaction", .obj (.hlp .transaction)),
   (n!"receive_action", .obj (.hlp .receiveAction)), (n!"answer_action", .obj (.hlp .answerAction)),
   (n!"fence_floor", .obj (.hlp .fenceFloor)), (n!"at_least", .obj (.hlp .atLeast)),
   (n!"batch_ok", .obj (.hlp .batchOk)), (n!"may_publish", .obj (.hlp .mayPublish)),
   (n!"wire_id", .obj (.fn .wireId)), (n!"parse_frame", .obj (.fn .parseFrame)),
   (n!"children", .obj (.fn .children)), (n!"_local_batch", .obj (.fn .localBatch)),
   (n!"_identities", .obj (.fn .identities)), (n!"_marks", .obj (.fn .marksOf)),
   (n!"create", .obj (.fn .create)), (n!"provision", .obj (.fn .provision))]

/-! ### Disk operations -/

/-- Take one decision of the surroundings. -/
def St.tick (s : St) : Fault × St := (s.env.fault.1, s.setEnv s.env.fault.2)

/-- An operation that reads the disk, or a statement of a database. If it is refused, it raises `c`
and has no effect. -/
def reading {A : Type} (c : Cls) (k : St → Except V A × St) (s : St) : Except V A × St :=
  match s.tick with
  | (.none, s) => k s
  | (.refuse, s) | (.late, s) => throwC c s
  | (.die, s) | (.dieLate, s) => (.error haltV, s.die)

/-- An operation on files outside a transaction, with its error or its effect. -/
def durably (act : World → Except Cls World) (s : St) : Res St :=
  match s.tick with
  | (.none, s) =>
    match act s.world with
    | .ok w => (.ok noneV, s.setWorld w)
    | .error c => throwC c s
  | (.refuse, s) => throwC .OSError s
  | (.late, s) =>
    match act s.world with
    | .ok w => throwC .OSError (s.setWorld w)
    | .error c => throwC c s
  | (.die, s) => (.error haltV, s.die)
  | (.dieLate, s) =>
    match act s.world with
    | .ok w => (.error haltV, (s.setWorld w).die)
    | .error _ => (.error haltV, s.die)

/-- `os.replace` of a flushed temporary file: an error means that the old file is still in place. -/
def replacing (act : World → World) (s : St) : Res St :=
  match s.tick with
  | (.none, s) => (.ok noneV, s.setWorld (act s.world))
  | (.refuse, s) | (.late, s) => throwC .OSError s
  | (.die, s) => (.error haltV, s.die)
  | (.dieLate, s) => (.error haltV, (s.setWorld (act s.world)).die)

/-- Is there a file? A final store file without a committed transaction is not recorded, it counts
as absent. -/
def present (w : World) : Place → Option Bool
  | .store r false => some (w.store r).isSome
  | .store r true => some (w.staged r).isSome
  | .anchor r false => some (w.anchor r).isSome
  | .anchor r true => some (w.stagedAnchor r).isSome
  | _ => none

/-- The path that a path or its text names. -/
def placeOf : V → Option Place
  | .obj (.path p) | .obj (.pathStr p) => some p
  | _ => none

/-- `path.open("xb")` with an empty body. -/
def createFile (p : Place) (w : World) : Except Cls World :=
  match p with
  | .store r false => if (w.store r).isSome then .error .FileExistsError else .ok w
  | .store r true =>
    if (w.staged r).isSome then .error .FileExistsError else .ok {w with staged := put w.staged r (some none)}
  | _ => .error .OSError

/-- `path.unlink()`. An uncommitted final store file is not recorded, so its removal succeeds. -/
def unlinkFile (p : Place) (w : World) : Except Cls World :=
  match p with
  | .store r false => .ok {w with store := put w.store r none}
  | .store r true =>
    if (w.staged r).isSome then .ok {w with staged := put w.staged r none} else .error .FileNotFoundError
  | .anchor r true =>
    if (w.stagedAnchor r).isSome then .ok {w with stagedAnchor := put w.stagedAnchor r none}
    else .error .FileNotFoundError
  | .anchor r false =>
    if (w.anchor r).isSome then .ok {w with anchor := put w.anchor r none} else .error .FileNotFoundError
  | _ => .error .OSError

/-- The first half of `move_once`: the file gets its final name. A staged store without a committed
transaction cannot be recorded under a final name; it is refused. -/
def linkFile (r : Ref) (anchor : Bool) (w : World) : Except Cls World :=
  if anchor then
    match w.stagedAnchor r with
    | none => .error .FileNotFoundError
    | some a =>
      if (w.anchor r).isSome then .error .FileExistsError else .ok {w with anchor := put w.anchor r (some a)}
  else
    match w.staged r with
    | none => .error .FileNotFoundError
    | some none => .error .OSError
    | some (some x) =>
      if (w.store r).isSome then .error .FileExistsError else .ok {w with store := put w.store r (some x)}

def putAnchor (p : Place) (x : Nat × Nat) (fresh : Bool) (w : World) : Except Cls World :=
  match p with
  | .anchor r false =>
    if fresh && (w.anchor r).isSome then .error .FileExistsError
    else .ok {w with anchor := put w.anchor r (some x)}
  | .anchor r true =>
    if fresh && (w.stagedAnchor r).isSome then .error .FileExistsError
    else .ok {w with stagedAnchor := put w.stagedAnchor r (some x)}
  | _ => .error .OSError

/-- Run the second operation if the first one succeeds. -/
def andThen (a b : St → Res St) (s : St) : Res St :=
  match a s with
  | (.ok _, s) => b s
  | r => r

/-! ### Connections and transactions -/

/-- One statement on connection `i`. -/
def onConn (i : Nat) (q : Name) (act : Part → World → Did) (s : St) : Res St :=
  match s.cell i with
  | some (.conn p opened n) =>
    if opened = false then throwC .SqlProgramming s else
    reading .SqlOperational (fun s =>
      match act p s.world with
      | .rows rs => new (.cursor rs (intV (-1))) s
      | .done k w => new (.cursor [] (nat k)) ((s.setWorld w).setCell i (.conn p opened (n + k)))
      | .fail c => throwC c s
      | .odd => odd "sql" s q) s
  | _ => odd "connection" s

def txnOf (i : Nat) (s : St) : Option (Part × World) := s.txns.lookup i

def dropTxn (i : Nat) (s : St) : St := s.setTxns (s.txns.filter (·.1 ≠ i))

/-- `BEGIN IMMEDIATE`. -/
def beginTxn (i : Nat) (s : St) : Res St :=
  match s.cell i with
  | some (.conn p opened _) =>
    if opened = false then throwC .SqlProgramming s
    else if (txnOf i s).isSome then throwC .SqlOperational s
    else reading .SqlOperational (fun s => (.ok noneV, s.setTxns ((i, p, s.world) :: s.txns))) s
  | _ => odd "connection" s

/-- `ROLLBACK`. -/
def rollback (i : Nat) (s : St) : St :=
  match txnOf i s with
  | some (p, w) => dropTxn i (s.setWorld (p.restore w s.world))
  | none => s

/-- `COMMIT`; if it raises, `transaction` rolls back. -/
def commitTxn (i : Nat) (s : St) : Res St :=
  if (txnOf i s).isNone then odd "commit" s else
  match s.tick with
  | (.none, s) => (.ok noneV, dropTxn i s)
  | (.refuse, s) => throwC .SqlOperational (rollback i s)
  | (.late, s) => throwC .SqlOperational (dropTxn i s)
  | (.die, s) => (.error haltV, s.die)
  | (.dieLate, s) => (.error haltV, (dropTxn i s).die)

/-- `connection.close()`: an open transaction is rolled back. -/
def closeConn (v : V) (s : St) : Res St :=
  match v with
  | .obj (.ref i) =>
    match s.cell i with
    | some (.conn p _ n) => (.ok noneV, (rollback i s).setCell i (.conn p false n))
    | _ => odd "close" s
  | _ => odd "close" s

def partOf : Place → Option Part
  | .store r false => some (.store r)
  | .store r true => some (.staged r)
  | .policy => some .policy
  | .site => some .site
  | _ => none

/-- Has the database file contents? -/
def filled (w : World) : Part → Bool
  | .policy => w.policy.isSome
  | .site => true
  | p => (storeIn w p).isSome

/-- `sqlite3.connect`. With a URI and `mode=rw` the file must exist. -/
def connectV (x : V) (s : St) : Res St :=
  let go (p : Place) (must : Bool) : Res St :=
    match partOf p with
    | none => odd "connect" s
    | some d => reading .SqlOperational (fun s =>
        if must && !filled s.world d then throwC .SqlOperational s else new (.conn d true 0) s) s
  match x with
  | .obj (.uri p true) => go p true
  | .obj (.path p) | .obj (.pathStr p) => go p false
  | _ => odd "connect" s

/-! ### Functions of the project that are not captured -/

/-- The store that the endpoint `self` has open, read in one operation. -/
def onStore (self : V) (k : Store → St → Res St) (s : St) : Res St :=
  match field s self n!"db" with
  | some (.obj (.ref i)) =>
    match s.cell i with
    | some (.conn p opened _) =>
      if opened = false then throwC .SqlProgramming s else
      reading .SqlOperational (fun s =>
        match storeIn s.world p with
        | some x => k x s
        | none => throwC .SqlOperational s) s
    | _ => odd "endpoint" s
  | _ => odd "endpoint" s

def dictV (kvs : List (Name × V)) : Cell := .dict (kvs.map fun e => (strV e.1, e.2))

/-- `Endpoint._record`: `World` keeps neither the identifiers nor the digest. -/
def recordV (x : Store) (s : St) : Res St :=
  match x.dev.record with
  | none => (.ok noneV, s)
  | some h => new (dictV
      [(n!"role", strV (if h.issuer then n!"issuer" else n!"taker")), (n!"new_session", labelV h.next),
       (n!"identifiers", .obj .unknown), (n!"document", bytesV h.document), (n!"digest", .obj .unknown),
       (n!"new_store", pathV (.store h.place false)), (n!"new_anchor", pathV (.anchor h.place false))]) s

/-- The rows of `chunks` in the order of their names. -/
def wholeRows (d : Device) : List V :=
  ((keys d.chunks).mergeSort).filterMap fun i => (dictGet d.chunks i).map fun b => .tup [nat i, bytesV b]

def heldSecret (d : Device) : V :=
  let roots := (((keys d.masks).filter fun i => 8 ≤ i && i ≤ 15).mergeSort).filterMap (dictGet d.masks)
  if roots.length = 8 then bytesV (d.dataKey ++ d.roundKey ++ roots.flatten) else noneV

/-- `peek(path)["session_state"]`. -/
def sessionState (d : Device) : Name :=
  if d.abandoned then n!"abandoned" else if d.closed then n!"closed_by_rollover"
  else if d.locked then (if d.opening.isSome then n!"waits_for_receipt" else n!"locked_by_an_earlier_version")
  else n!"open"

/-- `_ids(label, names)`. -/
def idText (label : Bytes) (n j : Nat) : Bytes := hexText label ++ dash ++ hexPad 8 n ++ dash ++ hexPad 2 j
def idTexts (label : Bytes) (ns : List Nat) : List V :=
  ns.flatMap fun n => (List.range 32).map fun j => textV (idText label n j)

/-- Do the fields of a ticket fit, and is the carrying key a whole block? -/
def ticketFits (names : List Nat) (carrier : Nat) (key : Bytes) : Bool :=
  key.length = 1040 && names.length < 250 && names.all (· < 4294967296) &&
    8 ≤ carrier && carrier < 4294967296

/-- The functions of `pilot/stream_rules.py`. -/
def receiveAction (a b c d e : Int) : Nat :=
  if 0 < b then (if a < c then (if 0 < d then (if 0 < e then 3 else 2) else 1) else 1) else 0
def answerAction (a b c : Int) : Nat := if 0 < a then (if 0 < b then (if 0 < c then 3 else 2) else 1) else 0
def fenceFloor (a b : Int) : Int := if a < b then b else a
def atLeast (a b : Int) : Nat := if a < b then 0 else 1
def batchOk (a b c d : Int) : Nat :=
  if 0 < a then (if 0 < b then (if 0 < c then (if 0 < d then 1 else 0) else 0) else 0) else 0
def mayPublish (a b c d e : Int) : Nat :=
  if 0 < a then 0 else
    if 0 < b then (if 0 < c then (if 0 < d then (if 0 < e then 1 else 0) else 0) else 0) else 0

/-- `ToeplitzHash.tag`. Only the hash of a round is taken apart from a ticket. -/
def tagV (C : Crypto) (key : Bytes) (size width : Nat) (pad x : Bytes) (s : St) : Res St :=
  if pad.length ≠ width ∨ x.length ≠ size then throwC .ValueError s
  else if size = 1088 ∧ width = 16 then (.ok (bytesV (C.roundTag key pad x)), s)
  else odd "tag" s

def wordBytes (w n : Nat) : Bytes := (List.range w).map fun i => UInt8.ofNat (n / 256 ^ (w - 1 - i))

/-- The rows of a table with a parameter list. -/
def rowsOf : List V → Option (List (List V))
  | [] => some []
  | .tup r :: vs => (rowsOf vs).map (r :: ·)
  | _ => none

/-- The program asks for random values of these lengths only. For any other length `token_hex` and `token_bytes` have no meaning here,
because the next value of the surroundings does not depend on the length. -/
def drawn (lengths : List Nat) (n : Nat) : Bool := lengths.contains n

/-- Functions that take no keyword and run no captured code. -/
def helper (C : Crypto) (h : Hlp) (args : List V) (s : St) : Res St :=
  match h, args with
  | .len, [v] =>
    match v with
    | .lit (.str n) | .lit (.bytes n) => (.ok (nat (decB n).length), s)
    | v => match elems s v with
      | some vs => (.ok (nat vs.length), s)
      | none => odd "len" s
  | .isinstance, [v, t] =>
    match classes t with
    | some ds => (.ok (boolV (ds.any (clsOf s v).under)), s)
    | none => odd "isinstance" s
  | .sorted, [v] =>
    match (drain s v).bind fun r => (natsOf r.1).map (·, r.2) with
    | some (ns, s) => new (.list (ns.mergeSort.map nat)) s
    | none => odd "sorted" s
  | .min, [a, b] =>
    match intOf a, intOf b with
    | some x, some y => (.ok (if y < x then b else a), s)
    | _, _ => odd "min" s
  | .max, [a, b] =>
    match intOf a, intOf b with
    | some x, some y => (.ok (if x < y then b else a), s)
    | _, _ => odd "max" s
  | .range, [.lit (.int n)] => (.ok (.tup ((List.range n).map nat)), s)
  | .range, [.lit (.int a), .lit (.int b)] => (.ok (.tup ((List.range' a (b - a)).map nat)), s)
  | .range, [.lit (.int a), .lit (.int b), .lit (.int k)] =>
    if k = 0 then throwC .ValueError s
    else (.ok (.tup ((List.range' a ((b - a + k - 1) / k) k).map nat)), s)
  | .zip, [a, b] =>
    match elems s a, elems s b with
    | some x, some y => new (.iter (List.zipWith (fun u v => .tup [u, v]) x y)) s
    | _, _ => odd "zip" s
  | .closing, [v] => (.ok (.obj (.closing v)), s)
  | .fromBytes, [.lit (.bytes n), .lit (.str o)] =>
    if o = n!"big" then (.ok (nat (number (decB n))), s) else odd "from_bytes" s
  | .compareDigest, [.lit (.bytes a), .lit (.bytes b)] => (.ok (boolV (a = b)), s)
  | .sha256, [.lit (.bytes n)] => (.ok (.obj (.digest (decB n) false)), s)
  | .tokenHex, [.lit (.int n)] =>
    if drawn [16, 32] n then
      match s.env.tokens with
      | [] => throwC .OSError s
      | t :: ts => (.ok (namedV (t + 1)), s.setEnv {s.env with tokens := ts})
    else odd "token_hex" s
  | .tokenBytes, [.lit (.int n)] =>
    if drawn [2192, 2272] n then
      match s.env.coins with
      | [] => throwC .OSError s
      | c :: cs => (.ok (bytesV c), s.setEnv {s.env with coins := cs})
    else odd "token_bytes" s
  | .abspath, [.obj (.pathStr p)] => (.ok (pathV p), s)
  | .transaction, [.obj (.ref i)] => (.ok (.obj (.txn i)), s)
  | .files, [.obj (.path .root), .lit (.int d), r] =>
    match roleOf r with
    | some r => (.ok (.tup [.obj (.path (.store ⟨r, d⟩ false)), .obj (.path (.anchor ⟨r, d⟩ false))]), s)
    | none => odd "_files" s
  | .count, [v] =>
    match v with
    | .lit (.int n) => if 1 ≤ n ∧ n ≤ 250 then (.ok noneV, s) else throwC .ValueError s
    | _ => throwC .ValueError s
  | .ids, [.lit (.bytes l), .tup ns] =>
    match natsOf ns with
    | some ns => (.ok (.tup (idTexts (decB l) ns)), s)
    | none => odd "_ids" s
  | .anchorId, [.obj (.ref i)] =>
    match s.cell i with
    | some (.conn p opened _) =>
      if opened = false then throwC .SqlProgramming s else
      reading .SqlOperational (fun s =>
        match storeIn s.world p with
        | some x => (.ok (namedV x.identity), s)
        | none => throwC .SqlOperational s) s
    | _ => odd "_anchor_id" s
  | .anchorText, [.obj (.named _ i), .lit (.int m)] => (.ok (.obj (.anchorText i m)), s)
  | .readMark, [.obj (.path (.anchor r false)), .obj (.named _ i)] =>
    reading .RuntimeError (fun s =>
      match s.world.anchor r with
      | some (j, m) =>
        if j = i ∧ m < 9223372036854775808 then (.ok (nat m), s) else throwC .RuntimeError s
      | none => throwC .RuntimeError s) s
  | .publishMark, [.obj (.path (.anchor r false)), .obj (.named _ i), .lit (.int m)] =>
    replacing (fun w => {w with anchor := put w.anchor r (some (i, m))}) s
  | .writeDurably, [p, .obj (.anchorText i m)] =>
    match placeOf p with
    | some p => andThen (durably (putAnchor p (0, 0) true)) (durably (putAnchor p (i, m) false)) s
    | none => odd "write_durably" s
  | .moveOnce, [.obj (.path (.store r true)), .obj (.path (.store q false))] =>
    if r = q then andThen (durably (linkFile r false)) (durably (unlinkFile (.store r true))) s
    else odd "move_once" s
  | .moveOnce, [.obj (.path (.anchor r true)), .obj (.path (.anchor q false))] =>
    if r = q then andThen (durably (linkFile r true)) (durably (unlinkFile (.anchor r true))) s
    else odd "move_once" s
  | .staged, [p] =>
    match placeOf p with
    | some (.store r false) => (.ok (.obj (.path (.store r true))), s)
    | some (.anchor r false) => (.ok (.obj (.path (.anchor r true))), s)
    | _ => odd "staged" s
  | .peek, [p] =>
    match placeOf p with
    | some (.store r false) => reading .SqlOperational (fun s =>
        match s.world.store r with
        | some x => new (dictV
            [(n!"profile", profileName), (n!"role", roleV x.role),
             (n!"session", textV (hexText (labelBytes x.dev.label))),
             (n!"session_state", strV (sessionState x.dev))]) s
        | none => throwC .SqlOperational s) s
    | _ => odd "peek" s
  | .xorBytes, [.lit (.bytes a), .lit (.bytes b)] =>
    let x := decB a
    let y := decB b
    if x.length = y.length then (.ok (bytesV (xorBytes x y)), s) else throwC .ValueError s
  | .receiptCut, [.obj .pilot6, .lit (.bytes n)] =>
    let pads := decB n
    if pads.length = 3072 then
      (.ok (.tup [bytesV (C.secret pads), bytesV (C.receiptKey pads), bytesV (C.receiptMasks pads)]), s)
    else throwC .ValueError s
  | .receiptParts, [.obj .pilot6, who, .lit (.bytes a), .lit (.bytes b), .lit (.bytes x)] =>
    match roleOf who with
    | some r =>
      let (a, b, x) := (decB a, decB b, decB x)
      if a.length = 8 ∧ b.length = 8 ∧ x.length = 2272 then (.ok (.obj (.parts r a b x)), s)
      else throwC .ValueError s
    | none => odd "receipt_parts" s
  | .receiptTags, [.obj .pilot6, .lit (.bytes k), .lit (.bytes m), .obj (.parts r a b x)] =>
    let (k, m) := (decB k, decB m)
    if k.length = 736 ∧ m.length = 64 then (.ok (bytesV (C.receipt r k m (number a) (number b) x)), s)
    else throwC .ValueError s
  | .openSite, [.obj (.path .site)] =>
    reading .SqlOperational (fun s => new (.conn .site true 0) s) s
  | .location, [.obj (.path .root), .obj (.path p)] =>
    if p = .site then (.ok (.obj (.path .site)), s) else throwC .ValueError s
  | .receiveAction, [a, b, c, d, e] =>
    match intOf a, intOf b, intOf c, intOf d, intOf e with
    | some a, some b, some c, some d, some e => (.ok (nat (receiveAction a b c d e)), s)
    | _, _, _, _, _ => odd "receive_action" s
  | .answerAction, a :: b :: rest =>
    match intOf a, intOf b, rest with
    | some a, some b, [] => (.ok (nat (answerAction a b 0)), s)
    | some a, some b, [c] =>
      match intOf c with
      | some c => (.ok (nat (answerAction a b c)), s)
      | none => odd "answer_action" s
    | _, _, _ => odd "answer_action" s
  | .fenceFloor, [a, b] =>
    match intOf a, intOf b with
    | some a, some b => (.ok (intV (fenceFloor a b)), s)
    | _, _ => odd "fence_floor" s
  | .atLeast, [a, b] =>
    match intOf a, intOf b with
    | some a, some b => (.ok (nat (atLeast a b)), s)
    | _, _ => odd "at_least" s
  | .batchOk, [a, b, c, d] =>
    match intOf a, intOf b, intOf c, intOf d with
    | some a, some b, some c, some d => (.ok (nat (batchOk a b c d)), s)
    | _, _, _, _ => odd "batch_ok" s
  | .mayPublish, [a, b, c, d, e] =>
    match intOf a, intOf b, intOf c, intOf d, intOf e with
    | some a, some b, some c, some d, some e => (.ok (nat (mayPublish a b c d e)), s)
    | _, _, _, _, _ => odd "may_publish" s
  | .row, [self] =>
    match field s self n!"_policy" with
    | some (.obj (.ref i)) =>
      match s.cell i with
      | some (.conn .policy opened _) =>
        if opened = false then throwC .SqlProgramming s else
        reading .SqlOperational (fun s =>
          match s.world.policy with
          | some p => (.ok (.tup [siteV p.pair, namedV p.client, namedV p.purpose, nat p.epoch,
              nat p.serial, bit p.revoked, labelV p.label, namedV p.left, namedV p.right]), s)
          | none => throwC .SqlOperational s) s
      | _ => odd "_row" s
    | _ => odd "_row" s
  | .record, [self] => onStore self recordV s
  | .tables, [self] => onStore self (fun _ s => new (.set tableNames) s) s
  | .whole, [self] =>
    match (field s self n!"role").bind roleOf with
    | some r => onStore self (fun x s => new (.list (if r = .alice then wholeRows x.dev else [])) s) s
    | none => odd "_whole" s
  | .heldSecret, [self] => onStore self (fun x s => (.ok (heldSecret x.dev), s)) s
  | .inventory, [self] => onStore self (fun x s => (.ok (nat x.dev.chunks.length), s)) s
  | .sends, [self, .lit (.int _)] =>
    match (field s self n!"role").bind roleOf with
    | some r => (.ok (boolV (r = .alice)), s)
    | none => odd "_sends" s
  | .result, [self, rec, state] =>
    match field s self n!"depth", rec with
    | some (.lit (.int d)), .obj (.ref i) =>
      match s.cell i with
      | some (.dict kvs) => new (.dict ([(strV n!"state", state)] ++ kvs ++ [(strV n!"depth", nat (d + 1))])) s
      | _ => odd "_result" s
    | _, _ => odd "_result" s
  | .closeEndpoint, [self] =>
    match field s self n!"pending", field s self n!"db" with
    | some (.obj (.ref i)), some db =>
      match s.cell i with
      | some (.dict _) => closeConn db (s.setCell i (.dict []))
      | _ => odd "close" s
    | _, _ => throwC .AttributeError s
  | h, _ => odd "function" s (encode (reprStr h))

/-- `Endpoint._seed_keys(issuer=...)`. -/
def seedKeysV (self : V) (issuer : Bool) (s : St) : Res St :=
  match (field s self n!"role").bind roleOf with
  | some r => if (r = .alice) = issuer then (.ok (nat 3), s) else throwC .ValueError s
  | none => odd "_seed_keys" s

/-- `Endpoint._ticket(label, names, carrier, key, issuer)`. -/
def ticketV (C : Crypto) (self label names carrier key issuer : V) (s : St) : Res St :=
  let who := match issuer with
    | .lit .none => (field s self n!"role").bind roleOf
    | v => roleOf v
  match who, field s self n!"data_hash", (field s self n!"session").bind labelOf, labelOf label with
  | some r, some (.obj (.hash k 1024 16)), some old, some new =>
    match (elems s names).bind natsOf, carrier, bytesOf key with
    | some ns, .lit (.int c), some b =>
      if ticketFits ns c b then (.ok (bytesV (C.ticket r k old new ns c b)), s) else throwC .ValueError s
    | _, _, _ => odd "_ticket" s
  | _, _, _, _ => odd "_ticket" s

/-- Methods of built-in objects; `v` is the object. -/
def methodCall (C : Crypto) (m : Mth) (v : V) (args : List V) (s : St) : Res St :=
  match m, v, args with
  | .execute, .obj (.ref i), [.lit (.str q)] => onConn i q (fun p => runSql p q []) s
  | .execute, .obj (.ref i), [.lit (.str q), .tup ps] => onConn i q (fun p => runSql p q ps) s
  | .fetchone, .obj (.ref i), [] =>
    match s.cell i with
    | some (.cursor [] _) => (.ok noneV, s)
    | some (.cursor (r :: rs) n) => (.ok r, s.setCell i (.cursor rs n))
    | _ => odd "fetchone" s
  | .close, v, [] => closeConn v s
  | .hex, .lit (.bytes n), [] => (.ok (textV (hexText (decB n))), s)
  | .toBytes, .lit (.int n), [.lit (.int w), .lit (.str o)] =>
    if o = n!"big" then
      if n < 256 ^ w then (.ok (bytesV (wordBytes w n)), s) else throwC .OverflowError s
    else odd "to_bytes" s
  | .startswith, .obj (.named b _), [.lit (.str p)] =>
    if p = n!"site-" then (.ok (boolV b), s) else odd "startswith" s
  | .strip, .obj (.named _ _), [] => (.ok v, s)
  | .append, .obj (.ref i), [x] =>
    match s.cell i with
    | some (.list vs) => (.ok noneV, s.setCell i (.list (vs ++ [x])))
    | _ => odd "append" s
  | .get, .obj (.ref i), k :: rest =>
    match s.cell i with
    | some (.dict kvs) =>
      match dictFind k kvs, rest with
      | some (some x), [] | some (some x), [_] => (.ok x, s)
      | some none, [] => (.ok noneV, s)
      | some none, [d] => (.ok d, s)
      | _, _ => odd "get" s
    | _ => odd "get" s
  | .get, .obj (.mod x), [.lit (.str k)] =>
    match constDicts.lookup x with
    | some d => (.ok ((d.lookup k).getD noneV), s)
    | none => odd "get" s
  | .pop, .obj (.ref i), [k] =>
    match s.cell i with
    | some (.dict kvs) =>
      match dictFind k kvs with
      | some (some x) => (.ok x, s.setCell i (.dict (dictDrop k kvs)))
      | some none => throwC .KeyError s
      | none => odd "pop" s
    | _ => odd "pop" s
  | .clear, .obj (.ref i), [] =>
    match s.cell i with
    | some (.dict _) => (.ok noneV, s.setCell i (.dict []))
    | _ => odd "clear" s
  | .open_, .obj (.path p), [.lit (.str mode)] =>
    if mode = n!"xb" then
      match durably (createFile p) s with
      | (.ok _, s) => (.ok (.obj .newFile), s)
      | r => r
    else odd "open" s
  | .exists_, .obj (.path p), [] =>
    reading .OSError (fun s =>
      match present s.world p with
      | some b => (.ok (boolV b), s)
      | none => odd "exists" s) s
  | .samefile, .obj (.path (.store r true)), [.obj (.path (.store q false))] =>
    if r = q then reading .OSError (fun s =>
      (.ok (boolV (decide (s.world.staged r = some (s.world.store r)))), s)) s
    else odd "samefile" s
  | .samefile, .obj (.path (.anchor r true)), [.obj (.path (.anchor q false))] =>
    if r = q then reading .OSError (fun s =>
      (.ok (boolV (decide (s.world.stagedAnchor r = s.world.anchor r))), s)) s
    else odd "samefile" s
  | .unlink, .obj (.path p), [] => durably (unlinkFile p) s
  | .resolve, .obj (.path _), [] => (.ok v, s)
  | .asUri, .obj (.path p), [] => (.ok (.obj (.uri p false)), s)
  | .tag, .obj (.hash k size width), [.lit (.bytes p), .lit (.bytes x)] =>
    tagV C k size width (decB p) (decB x) s
  | .digest, .obj (.digest x false), [] => (.ok (.obj (.digest x true)), s)
  | m, _, _ => odd "method call" s (encode (reprStr m))

end BCRun
