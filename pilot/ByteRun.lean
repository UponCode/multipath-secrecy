import BCRun.End
import BCRun.Fast

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Runs the captured bytecode of the controller (`BCRun.callF` in the quicker form `BCRun.fast`) on recorded scripts. The random
bytes, the order of random tokens, the arguments and, in scripts with failures, the decisions of the
surroundings come from the Python run. Every line is one command: how it ended, its result, and the fields of `World`
for the epochs 0 to 3 without `handle` and `ctl`, which the bytecode does not use. A byte string is shown as its length and
its value modulo 2^61-1 (`brief`). This checks the contracts of the primitives on executions. It is not part of any proof.
-/
namespace ByteRun

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
def showHex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexDigit (x.toNat / 16),hexDigit (x.toNat % 16)])
def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def readHex (s : String) : Bytes :=
  let rec go : List Char → List UInt8 → List UInt8
    | a::b::rest, out => go rest (UInt8.ofNat (16 * digit a + digit b) :: out)
    | _, out => out.reverse
  if s == "-" then [] else go s.toList []

def bigEndian (width n : Nat) : Bytes := (List.range width).map fun i => UInt8.ofNat (n / 256^(width-1-i))

/-- Parity of all bits by folding. -/
def parity (n : Nat) : Nat :=
  ([13,12,11,10,9,8,7,6,5,4,3,2,1,0].foldl (fun x k => x ^^^ (x >>> 2^k)) n) % 2

/-- ToeplitzHash.tag with 128-bit tags. -/
def toeplitz (size : Nat) (key pad value : Bytes) : Bytes :=
  let whole := number key
  let mask := 2^(8*size) - 1
  let m := number value
  let acc := (List.range 128).foldl (fun acc p => 2*acc + parity (m &&& ((whole >>> (128-p)) &&& mask))) 0
  bigEndian 16 (acc ^^^ number pad)

def padded (n : Nat) (b : Bytes) : Bytes := b ++ List.replicate (n - b.length) 0
def code : Role → UInt8 | .alice => 1 | .bob => 2
def mark : Bytes := [73,67,45,67,84,76]   -- IC-CTL

/-- The byte layouts of profile 6 for tickets and receipts. -/
def profile6 : Crypto where
  roundTag := toeplitz 1088
  ticket := fun role dataKey old new names carrier key =>
    let text := padded 1024 (mark ++ [2,5,6,code role] ++ bigEndian 8 old ++ bigEndian 8 new ++
      [UInt8.ofNat names.length] ++ names.flatMap word)
    let cipher := xorBytes text (key.take 1024)
    word carrier ++ cipher ++ toeplitz 1024 dataKey (key.drop 1024) cipher
  secret := fun p => p.take 2272
  receiptKey := fun p => slice p 2272 3008
  receiptMasks := fun p => p.drop 3008
  receipt := fun role key masks old new secret =>
    let text := padded 2880 (mark ++ [2,6,6,code role,code role.other] ++ bigEndian 8 old ++
      bigEndian 8 new ++ secret)
    (List.range 4).flatMap fun i =>
      toeplitz 720 key (slice masks (16*i) (16*i+16)) (slice text (720*i) (720*i+720))

/-- Length and value modulo 2^61-1 of a byte string. -/
def brief (b : Bytes) : String := s!"{b.length}x{number b % (2^61 - 1)}"
def joinNat (xs : List Nat) : String := " ".intercalate (xs.map toString)
def table (t : List (Nat × Bytes)) : String :=
  ",".intercalate ((t.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun x => s!"{x.1}:{brief x.2}")
def bit (b : Bool) : Nat := b.toNat

def place : Option Ref → String
  | none => "-"
  | some r => s!"{bit (r.role == .bob)}.{r.index}"

def showDevice (s : Store) : String :=
  let d := s.dev
  joinNat [bit (s.role == .bob),d.label,d.depth] ++ s!" {brief d.roundKey} {brief d.dataKey} " ++ joinNat [
      s.generation,d.starts,d.checks,d.answers,d.outstanding,d.floor,d.phase,bit d.closed,bit d.locked,
      bit d.abandoned,d.released,s.identity,s.mark,d.startCap,d.checkCap,d.answerCap,d.sessionCap] ++
    s!" m={table d.masks} c={table d.chunks} r=" ++
      ",".intercalate ((d.recovery.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun x => s!"{x.1}:{brief x.2.1}/{brief x.2.2}") ++
    (match d.record with
      | none => " d-"
      | some k => s!" d={bit k.issuer} {k.next} {brief k.document} {place (some k.place)}") ++
    (match d.opening with
      | none => " o-"
      | some o => s!" o={brief o.key} {brief o.masks} {o.old} {o.left}") ++ s!" i={place s.intent}"

def showAnchor : Option (Nat × Nat) → String
  | none => "a-"
  | some a => s!"a={a.1}:{a.2}"

/-- The files of one device and epoch, under the final and the staging names. -/
def showPlace (w : World) (r : Ref) : String :=
  let final := match w.store r with
    | none => ""
    | some s => "[" ++ showDevice s ++ "]"
  let staged := match w.staged r with
    | none => ""
    | some none => "[empty]"
    | some (some s) => "[" ++ showDevice s ++ "]"
  let one (name text : String) (a : Option (Nat × Nat)) :=
    if text == "" && a.isNone then "" else s!" {name}{place (some r)}{text}{showAnchor a}"
  one "F" final (w.anchor r) ++ one "T" staged (w.stagedAnchor r)

def showWorld (w : World) : String :=
  "".intercalate ((List.range 4).flatMap fun i => [showPlace w ⟨.alice,i⟩,showPlace w ⟨.bob,i⟩]) ++
  (match w.policy with
    | none => " P-"
    | some p => " P" ++ joinNat [p.pair,p.client,p.purpose,p.epoch,p.serial,bit p.revoked,p.label,p.left,
        p.right,p.sender,p.receiver,p.prior,p.pending]) ++
  (match w.site with
    | none => " S-"
    | some s => " S" ++ joinNat ([s.pair,s.low,s.high,s.epoch,s.serial,s.sender,s.receiver,bit s.revoked,
        s.owner,s.stamp] ++
        (s.spent.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).flatMap
          fun x => [x.1,x.2]))

def showResult : Option Shown → String
  | none => "-"
  | some (.frames xs) => "frames " ++ " ".intercalate (xs.map showHex)
  | some (.reply none) => "reply none"
  | some (.reply (some a)) => "reply " ++ showHex a
  | some (.verdict b) => s!"verdict {bit b}"
  | some (.recovered (.ack a)) => "ack " ++ showHex a
  | some (.recovered (.frames a b)) => "saved " ++ showHex a ++ " " ++ showHex b
  | some (.settled b) => s!"settled {bit b}"
  | some (.batch b) => "batch " ++ joinNat ([b.label,b.generation] ++ b.names) ++ " ids " ++
      joinNat (b.identifiers.flatMap fun k => [k.1,k.2.1,k.2.2]) ++ " keys " ++ " ".intercalate (b.keys.map showHex)
  | some (.document d) => "document " ++ showHex d
  | some (.epoch n) => s!"epoch {n}"

/-- `*` stands for an argument of a wrong type. -/
def loose {A : Type} (f : String → A) (s : String) : Loose A := if s == "*" then .other else .val (f s)
def nat (s : String) : Nat := s.toNat?.getD 0
def int (s : String) : Int := s.toInt?.getD 0

/-- `pair,client,purpose,epoch,serial` -/
def readRequest (s : String) : Loose Request :=
  match s.splitOn "," with
  | [a,b,c,d,e] => .val ⟨loose nat a,loose nat b,loose nat c,loose int d,loose int e⟩
  | _ => .other

def readPosition (s : String) : Loose Position :=
  match s.splitOn "," with
  | [a,b,c] => .val ⟨loose nat a,loose int b,loose int c⟩
  | _ => .other

def listOf {A : Type} (f : String → A) (s : String) : Loose (List (Loose A)) :=
  if s == "*" then .other else .val (((s.splitOn ",").filter (· ≠ "")).map (loose f))

def parseCommand (f : List String) : Option Command :=
  match f with
  | ["construct",p] => some (.construct (loose nat p))
  | ["close"] => some .close
  | ["revoke"] => some .revoke
  | ["start",r] => some (.start (readRequest r))
  | ["receive",r,xs] => some (.receive (readRequest r) (listOf readHex xs))
  | ["finish",r,x] => some (.finish (readRequest r) (loose readHex x))
  | ["settle",r,p,q] => some (.settle (readRequest r) (readPosition p) (loose (· == "1") q))
  | ["recover",r] => some (.recoverPrefix (readRequest r))
  | ["release",r,ns] => some (.release (readRequest r) (listOf int ns))
  | ["offer",r] => some (.offer (readRequest r))
  | ["rotate",r,x] => some (.rotate (readRequest r) (loose readHex x))
  | _ => none

def faultOf : Char → Fault
  | 'r' => .refuse | 'l' => .late | 'd' => .die | 'D' => .dieLate | _ => .none

/-- `coins|tokens|faults`, a letter for every fault. -/
def environment (coins tokens faults : String) : Env :=
  ⟨faults.toList.map faultOf,(coins.splitOn " ").filterMap fun s => if s == "" then none else some (readHex s),
    (tokens.splitOn " ").filterMap String.toNat?,[]⟩

def tableOf {A : Type} (f : Ref → Option A) : List (Ref × A) :=
  ((List.range 6).flatMap fun i => [(⟨.alice,i⟩ : Ref),⟨.bob,i⟩]).filterMap fun r => (f r).map (r,·)
def lookIn {A : Type} (t : List (Ref × A)) (r : Ref) : Option A := (t.find? (·.1 = r)).map (·.2)

/-- The same files, as tables that are read quickly. -/
def tidy (w : World) : World :=
  {w with
    store := lookIn (tableOf w.store), anchor := lookIn (tableOf w.anchor)
    staged := lookIn (tableOf w.staged), stagedAnchor := lookIn (tableOf w.stagedAnchor)}

def decode (x : Nat) : String :=
  String.ofList ((BCRun.decB x).map fun b => Char.ofNat b.toNat)

def showWrong : Option BCRun.Wrong → String
  | none => ""
  | some (.noMeaning a x) => s!" WRONG no meaning: {a} {decode x}"
  | some .depth => " WRONG depth"
  | some .diverges => " WRONG diverges"

def depth : Nat := 14
def fuel : Nat := 100000000

def root : BCRun.V := BCRun.rootV
def registry : BCRun.V := BCRun.registryV

def runner : BCRun.Runner := BCRun.fast profile6 fuel depth

/-! ### What a run uses, for `scripts/bytecode_account.py` -/

def word (s : String) : String := (s.splitOn ".").getLastD s

/-- The constructor of an object. -/
def objName : BCRun.Obj → String
  | .foreign => "foreign" | .neg _ => "neg" | .named _ _ => "named" | .pathStr _ => "pathStr"
  | .message => "message" | .uri _ _ => "uri" | .anchorText _ _ => "anchorText" | .cls _ => "cls"
  | .mod _ => "mod" | .hlp _ => "hlp" | .mth _ => "mth" | .fn _ => "fn" | .bound _ _ => "bound"
  | .raw _ => "raw" | .fixed _ => "fixed"
  | .inner _ _ _ _ => "inner" | .gen _ _ _ _ => "gen" | .manager _ _ => "manager" | .txn _ => "txn"
  | .closing _ => "closing" | .newFile => "newFile" | .inst _ _ => "inst" | .exc _ _ => "exc"
  | .ref _ => "ref" | .path _ => "path" | .hash _ _ _ => "hash" | .pilot6 => "pilot6"
  | .profile => "profile" | .digest _ _ => "digest" | .parts _ _ _ _ => "parts" | .unknown => "unknown"
  | .exitTxn _ => "exitTxn" | .exitClosing _ => "exitClosing" | .exitCore _ => "exitCore"
  | .exitFile => "exitFile" | .exitManager _ _ _ _ => "exitManager" | .halt => "halt"

def placeName : BCRun.Place → String
  | .root => "root" | .policy => "policy" | .site => "site"
  | .store _ s => if s then "store.staged" else "store" | .anchor _ s => if s then "anchor.staged" else "anchor"

/-- The sort of a value; for a heap object that of its cell. -/
def shape (s : BCRun.St) : BCRun.V → String
  | .lit .none => "none" | .lit (.bool _) => "bool" | .lit (.int _) => "int" | .lit (.str _) => "str"
  | .lit (.bytes _) => "bytes" | .lit _ => "code" | .tup _ => "tup"
  | .obj (.ref i) => match s.cell i with
    | some (.list _) => "ref:list" | some (.set _) => "ref:set" | some (.dict _) => "ref:dict"
    | some (.inst c _) => "ref:" ++ word (reprStr c) | some (.conn _ _ _) => "ref:conn"
    | some (.cursor _ _) => "ref:cursor" | some (.iter _) => "ref:iter" | some (.iterList _ _) => "ref:iterList"
    | some (.var _) => "ref:var" | none => "ref:none"
  | .obj (.inst c _) => "inst:" ++ word (reprStr c)
  | .obj (.path p) => "path:" ++ placeName p
  | .obj (.pathStr p) => "pathStr:" ++ placeName p
  | .obj o => objName o

deriving instance Repr for PyBC.BinOp, PyBC.CmpOp

def binName (o : PyBC.BinOp) : String := word (reprStr o)
def cmpName (o : PyBC.CmpOp) : String := word (reprStr o)

/-- A callable: the primitive or the captured function. -/
def callee : BCRun.V → String
  | .obj (.hlp h) => "hlp " ++ word (reprStr h)
  | .obj (.mth m) => "mth " ++ word (reprStr m)
  | .obj (.cls c) => "class " ++ word (reprStr c)
  | .obj (.fn f) => "captured " ++ word (reprStr f)
  | .obj (.raw f) => "raw " ++ word (reprStr f)
  | .obj (.bound f _) => "captured " ++ word (reprStr f)
  | .obj (.inner f i _ _) => s!"nested {word (reprStr f)}_{i}"
  | .obj o => "exit " ++ objName o
  | _ => "exit"

def partName : Part → String
  | .store _ | .staged _ => "store" | .policy => "policy" | .site => "site"

/-- The name of an operation; its arguments that are not in the name follow. -/
def opName (s : BCRun.St) (o : PyBC.Op) (vs : List BCRun.V) : String × List BCRun.V :=
  match o, vs with
  | .global x, vs => ("global " ++ decode x, vs)
  | .attr a, vs => ("attr " ++ decode a, vs)
  | .storeAttr a, vs => ("storeAttr " ++ decode a, vs)
  | .subscr, vs => ("op subscr", vs) | .slice, vs => ("op slice", vs) | .storeSubscr, vs => ("op storeSubscr", vs)
  | .binary o _, vs => ("binary " ++ binName o, vs) | .compare o, vs => ("compare " ++ cmpName o, vs)
  | .iter, vs => ("op iter", vs) | .list, _ => ("op list", []) | .listExtend, vs => ("op listExtend", vs)
  | .listAppend, vs => ("op listAppend", vs) | .listToTuple, vs => ("op listToTuple", vs)
  | .set, _ => ("op set", []) | .setAdd, vs => ("op setAdd", vs) | .dict, _ => ("op dict", [])
  | .mapAdd, vs => ("op mapAdd", vs) | .dictUpdate, vs => ("op dictUpdate", vs)
  | .dictMerge, vs => ("op dictMerge", vs) | .format, vs => ("op format", vs)
  | .formatSpec, vs => ("op formatSpec", vs) | .joinStr, _ => ("op joinStr", [])
  | .callKw, g :: vs => (callee g ++ " with keywords", vs.dropLast)
  | .call, g :: vs => match g, vs with
    | .obj (.mth m), .obj (.ref i) :: .lit (.str q) :: _ => match s.cell i, m with
      | some (.conn p _ _), .execute | some (.conn p _ _), .executemany =>
        (s!"sql {word (reprStr m)} {partName p} {decode q}", [])
      | _, _ => (callee g, vs)
    | _, _ => (callee g, vs)
  | .callEx, g :: vs => (callee g ++ " with an argument tuple", vs)
  | .call, [] | .callKw, [] | .callEx, [] => ("op call", [])
  | .exitExc, vs => ("op exitExc", vs) | .mkFun, _ => ("op mkFun", []) | .setFunAttr k, _ => (s!"op setFunAttr {k}", [])
  | .raise, vs => ("op raise", vs.take 1) | .unbound _, _ => ("op unbound", []) | .stopIter, _ => ("op stopIter", [])
  | .yield, _ => ("op yield", [])

/-- Write one line for a primitive that was used by a live process: name, sorts of the arguments, outcome. -/
def used {A : Type} (s : BCRun.St) (name : String) (vs : List BCRun.V) (good : A → String)
    (r : Except BCRun.V A × BCRun.St) : Except BCRun.V A × BCRun.St :=
  if s.mode.isLive then
    let outcome := match r with
      | (.ok a, _) => good a
      | (.error e, t) => match t.mode with
        | .live => match e with | .obj (.exc c _) => "raises " ++ word (reprStr c) | _ => "raises"
        | .idle => "left" | .dead => "lost" | .wrong _ => "wrong"
    dbgTrace ("USE " ++ name ++ "\t" ++ " ".intercalate (vs.map (shape s)) ++ "\t" ++ outcome) fun _ => r
  else r

def ok {A : Type} : A → String := fun _ => "ok"

/-- The same primitives; every use writes a line to the error output. -/
def watched (O : PyBC.Ops BCRun.Obj BCRun.St) : PyBC.Ops BCRun.Obj BCRun.St where
  op o vs cur s := let n := opName s o vs; used s n.1 n.2 ok (O.op o vs cur s)
  test t vs cur s := used s (match t with
    | .truth => "test truth" | .contains => "test contains" | .excMatch => "test excMatch") vs toString (O.test t vs cur s)
  next v cur s := used s "next" [v] (fun x => if x.isSome then "ok" else "end") (O.next v cur s)
  method a v cur s := used s ("method " ++ decode a) [v] ok (O.method a v cur s)
  enter v cur s := used s "enter" [v] ok (O.enter v cur s)
  unpack n a v cur s := used s (if a.isSome then "unpack star" else "unpack") [v] ok (O.unpack n a v cur s)
  same := O.same
  newCell := O.newCell
  cellGet := O.cellGet
  cellSet := O.cellSet

/-- `BCRun.callF` over other code objects, for the changed programs of `check_bytecode.py --changed`,
and with a trace: every finished frame writes the positions it has executed to the error output.
With `uses` the primitives are `watched`. -/
def variant (codes : PyBC.Gen.Fn → Option Nat → Option PyBC.Code) (trace uses : Bool) : Nat → BCRun.Runner
  | 0 => fun _ _ _ _ _ s => BCRun.lostRun .depth s
  | d + 1 => fun f i y args cells s =>
    match codes f i with
    | none => BCRun.lostRun (.noMeaning "code" 0) s
    | some c =>
      let dec := if trace then BCRun.decodedOf f i c else BCRun.decoded c
      let rec go (O : PyBC.Ops BCRun.Obj BCRun.St) : Nat → Nat → PyBC.Cfg Nat BCRun.Obj BCRun.St →
          Nat × PyBC.Cfg Nat BCRun.Obj BCRun.St
        | 0, seen, r => (seen, r)
        | n + 1, seen, .run pc d => go O n (seen ||| (1 <<< pc)) (BCRun.fastStep O c dec pc d)
        | _ + 1, seen, r => (seen, r)
      let (seen, r) := go ((if uses then watched else id) (BCRun.prims profile6 (variant codes trace uses d) f y)) fuel 0 (c.start args cells s)
      let out (_ : Unit) := match r with
        | .done o t => BCRun.give o t
        | _ => BCRun.lostRun .diverges s
      if trace then
        dbgTrace s!"FRAME {f.ctorIdx} {match i with | none => 0 | some i => i + 1} {seen}" out
      else out ()

/-- Function `f` with other instructions (`unit, opcode, argument`) and integer constants
(`position, value`). -/
def changed (f : Nat) (units : List (Nat × Nat × Nat)) (consts : List (Nat × Nat)) (g : PyBC.Gen.Fn)
    (i : Option Nat) : Option PyBC.Code :=
  (BCRun.codeOf g i).map fun c =>
    if g.ctorIdx = f && i.isNone then
      let units := units.foldl (fun n (u, op, a) =>
        n - ((n >>> (16 * u)) % 65536) <<< (16 * u) + (op + 256 * a) <<< (16 * u)) c.units
      {c with units := units, consts := consts.foldl (fun cs (k, n) => cs.set k (.int n)) c.consts}
    else c

/-- `f u:op:arg,...  k:n,...` -/
def readChange (f units consts : String) : PyBC.Gen.Fn → Option Nat → Option PyBC.Code :=
  let parts (s : String) := ((s.splitOn ",").filter (· ≠ "")).map fun t => (t.splitOn ":").map nat
  changed (nat f) ((parts units).filterMap fun | [u, op, a] => some (u, op, a) | _ => none)
    ((parts consts).filterMap fun | [k, n] => some (k, n) | _ => none)

/-! ### How a command ended -/

section
open BCRun PyBC.Gen
variable (C : Crypto) (run : Runner) (root registry : V)

/-- Arguments and keyword arguments of a call, in another form. -/
abbrev Form := Fn → List V → List (PyBC.Name × V) → List V × List (PyBC.Name × V)

/-- Other forms of a call of a command: without the request, with the request also or only as a keyword argument, with one
argument more, with an unknown keyword argument, with the last argument as a keyword argument. -/
def formOf (x : String) : Form := fun f args kw =>
  match x, args with
  | "missing", _ :: rest => (rest, kw)
  | "twice", r :: _ => (args, kw ++ [(n!"req", r)])
  | "named", r :: rest => (rest, kw ++ [(n!"req", r)])
  | "more", _ => (args ++ [noneV], kw)
  | "unknown", _ => (args, kw ++ [(n!"other", noneV)])
  | "last", _ => (args.dropLast, kw ++ [(f.info.params.getD args.length 0, args.getLastD noneV)])
  | _, _ => (args, kw)

/-- One command, with one run: what `step` gives, how the call ended, and the result of the call. -/
def both (m : Proc) (e : HEnv) (c : Command) (form : Form := fun _ a k => (a, k)) : (Proc × Option Shown) × End (Option Shown) × Option (BCRun.Res BCRun.St) :=
  match m.st.mode with
  | .live =>
    match c with
    | .close => ((ended m.st, none), .skipped, none)
    | .construct p =>
      let r := callV C run (clsV .Controller) [root, looseV siteV p] [(n!"registry", registry)]
        ((fresh m.st.world .live).setEnv e)
      (match r with
        | (.ok v, s) => match s.mode with
          | .live => (⟨s, some v⟩, none)
          | _ => (ended s, none)
        | (.error _, s) => (ended s, none), callEnd (fun _ => some none) r, some r)
    | c =>
      match m.ctl, target c with
      | some v, some (f, args, kw) =>
        let r := callFn run f (v :: (form f args kw).1) (form f args kw).2 {(m.st.setEnv e) with saves := [], out := []}
        (finished v c r, callEnd (shownOf c) r, some r)
      | _, _ => ((m, none), .skipped, none)
  | _ => ((m, none), .noMeaning, none)

/-- The script runs `step` and `stepEnd`. -/
theorem both_eq (m : Proc) (e : HEnv) (c : Command) :
    (both C run root registry m e c).1 = step C run root registry m e c ∧
      (both C run root registry m e c).2.1 = stepEnd C run root registry m e c := by
  unfold both step stepEnd
  cases m.st.mode <;> try exact ⟨rfl, rfl⟩
  cases c <;> try exact ⟨rfl, rfl⟩
  all_goals cases m.ctl <;> exact ⟨rfl, rfl⟩

/-- Provisioning, with one run: `provisioned` and `provisionEnd`. -/
def bothBoot (client purpose label limit starts sessions : Nat) (e : HEnv) : Proc × End Nat × Option (BCRun.Res BCRun.St) :=
  let r := callV C run (.obj (.fn .provisionPair)) [root, namedV client, namedV purpose, labelV label]
    [(n!"limit", BCRun.nat limit), (n!"starts", BCRun.nat starts), (n!"sessions", BCRun.nat sessions),
      (n!"registry", registry)] ((fresh noFiles .live).setEnv e)
  (ended r.2, callEnd siteOf r, some r)

theorem bothBoot_eq (client purpose label limit starts sessions : Nat) (e : HEnv) :
    (bothBoot C run root registry client purpose label limit starts sessions e).1 =
        provisioned C run root registry client purpose label limit starts sessions e ∧
      (bothBoot C run root registry client purpose label limit starts sessions e).2.1 =
        provisionEnd C run root registry client purpose label limit starts sessions e := ⟨rfl, rfl⟩
end

/-- The end of a call; for an exception also its class, which `End` does not have. -/
def showEnd {A : Type} (value : A → String) (x : BCRun.End A) (r : Option (BCRun.Res BCRun.St)) : String :=
  match x with
  | .returned a => " end=returned" ++ value a
  | .raised => match r with
    | some (.error (.obj (.exc c _)), _) => " end=raised " ++ word (reprStr c)
    | _ => " end=raised ?"
  | .lost => " end=lost" | .skipped => " end=skipped" | .noMeaning => " end=noMeaning"

/-- The runner that the options ask for, and `--left`: show how many decisions of the surroundings a call has not used. -/
def runnerOf (options : List String) : IO (BCRun.Runner × Bool) :=
  match options with
  | [] | [""] => pure (runner, false)
  | ["--left"] => pure (runner, true)
  | ["--trace"] => pure (variant BCRun.codeOf true false depth, false)
  | ["--uses"] => pure (variant BCRun.codeOf true true depth, false)
  | ["--uses", "--left"] => pure (variant BCRun.codeOf true true depth, true)
  | ["--change", f, units, consts] => pure (variant (readChange f units consts) false false depth, false)
  | _ => throw (IO.userError "options")

/-- One script and its transcript. -/
def play (runner : BCRun.Runner) (left : Bool) (file : String) (out : IO.FS.Stream) : IO Unit := do
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  let first :: rest := lines | throw (IO.userError "empty script")
  let [head,coins,tokens,faults] := first.splitOn "|" | throw (IO.userError "first line")
  let [label,limit,starts,sessions] := (head.splitOn " ").filterMap String.toNat?
    | throw (IO.userError "parameters")
  let (p,x,r) := bothBoot profile6 runner root registry 1 2 label limit starts sessions
    (environment coins tokens faults)
  let mut m := p
  let unused (r : Option (BCRun.Res BCRun.St)) : String := match left, r with
    | true, some (_, s) => s!" left={s.env.faults.length}"
    | _, _ => ""
  out.putStrLn s!"boot{showEnd (fun n => s!" {n}") x r}{showWorld m.world}{unused r}{showWrong m.wrong}"
  out.flush
  for line in rest do
    let [cmd,coins,tokens,faults] := line.splitOn "|" | throw (IO.userError "line")
    let (cmd, form) := match cmd.splitOn " @" with | [cmd, x] => (cmd, formOf x) | _ => (cmd, formOf "")
    let some c := parseCommand (cmd.splitOn " ") | throw (IO.userError ("command " ++ cmd))
    let ((q,x),y,r) := both profile6 runner root registry m (environment coins tokens faults) c form
    m := {q with st := q.st.setWorld (tidy q.st.world)}
    out.putStrLn s!"{showResult x}{showEnd (fun _ => "") y r} live={bit m.live}{showWorld m.world}{unused r}{showWrong m.wrong}"
    out.flush

end ByteRun

-- `lean --run` would run the `main` of `HostGame`, which `BCRun.End` imports. `BYTERUN` names a file with a file name for the
-- trace, the options (with tabs between them) and the scripts, a line for each. The transcript of a script `x` goes to `x.got`.
#eval show IO Unit from do
  if let some request ← IO.getEnv "BYTERUN" then
    let trace :: options :: scripts := (← IO.FS.readFile request).splitOn "\n" | throw (IO.userError "BYTERUN")
    let _ ← IO.setStderr (.ofHandle (← IO.FS.Handle.mk trace .write))
    let (runner, left) ← ByteRun.runnerOf (options.splitOn "\t")
    for script in scripts do
      ByteRun.play runner left script (.ofHandle (← IO.FS.Handle.mk (script ++ ".got") .write))
