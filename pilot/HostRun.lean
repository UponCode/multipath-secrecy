import HostHistory

set_option autoImplicit false
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

/-!
Runs the translated controller of HostSource.lean on a recorded script. The
random bytes, the order of random tokens and the arguments come from the Python
run. This checks the translation and the leaf meanings on executions. It is not
part of any proof.
-/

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

def brief (b : Bytes) : Nat := number b % (2^61 - 1)
def joinNat (xs : List Nat) : String := " ".intercalate (xs.map toString)
def table (t : List (Nat × Bytes)) : String :=
  ",".intercalate ((t.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun x => s!"{x.1}:{brief x.2}")
def bit (b : Bool) : Nat := b.toNat

def showStore (w : World) (r : Ref) : String :=
  match w.store r, w.anchor r with
  | some s, some a =>
    let d := s.dev
    s!"[{bit (r.role == .bob)} {r.index} " ++ joinNat [d.label,d.depth,brief d.roundKey,brief d.dataKey,
      s.generation,d.starts,d.checks,d.answers,d.outstanding,d.floor,d.phase,bit d.closed,bit d.locked,
      bit d.abandoned,d.released,s.identity,a.1,bit (a.2 == s.mark)] ++
      s!" m={table d.masks} c={table d.chunks} r={table (d.recovery.map fun x => (x.1,x.2.1++x.2.2))}" ++
      s!" d={match d.record with | none => 0 | some k => brief k.document}]"
  | _, _ => ""

def showWorld (w : World) : String :=
  "".intercalate ((List.range 4).flatMap fun i => [showStore w ⟨.alice,i⟩,showStore w ⟨.bob,i⟩]) ++
  (match w.policy with
    | none => " P-"
    | some p => " P" ++ joinNat [p.pair,p.client,p.purpose,p.epoch,p.serial,bit p.revoked,p.label,p.left,
        p.right,p.prior,p.pending]) ++
  (match w.site with
    | none => " S-"
    | some s => " S" ++ joinNat ([s.pair,s.low,s.high,s.epoch,s.serial,bit s.revoked,s.owner,s.stamp] ++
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

def parseCommand (pair : Nat) (f : List String) : Option Command := do
  let nat (s : String) : Nat := s.toNat?.getD 0
  let req (e s : String) : Loose Request :=
    .val ⟨.val pair,.val 1,.val 2,.val (nat e : Int),.val (nat s : Int)⟩
  match f with
  | ["construct"] => some (.construct (.val pair))
  | ["close"] => some .close
  | ["revoke"] => some .revoke
  | ["start",e,s] => some (.start (req e s))
  | ["receive",e,s,x,y] => some (.receive (req e s) (.val [.val (readHex x),.val (readHex y)]))
  | ["finish",e,s,x] => some (.finish (req e s) (.val (readHex x)))
  | ["settle",e,s,l,n,q] => some (.settle (req e s) (.val ⟨.val (nat l),.val (nat e : Int),.val (nat n : Int)⟩)
      (.val (q == "1")))
  | ["recover",e,s] => some (.recoverPrefix (req e s))
  | "release"::e::s::ns => some (.release (req e s) (.val (ns.map fun n => .val (nat n : Int))))
  | ["offer",e,s] => some (.offer (req e s))
  | ["rotate",e,s,x] => some (.rotate (req e s) (.val (readHex x)))
  | _ => none

def environment (coins tokens : String) : Env :=
  ⟨[],(coins.splitOn " ").filterMap fun s => if s == "" then none else some (readHex s),
    (tokens.splitOn " ").filterMap String.toNat?,[]⟩

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one script required")
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  let first :: rest := lines | throw (IO.userError "empty script")
  let [head,coins,tokens] := first.splitOn "|" | throw (IO.userError "first line")
  let [label,limit,starts,sessions] := (head.splitOn " ").filterMap String.toNat?
    | throw (IO.userError "parameters")
  let e := environment coins tokens
  let (r,_,w) := provisionPair 1 2 label limit starts sessions e
    { store := fun _ => none, anchor := fun _ => none, staged := fun _ => none, stagedAnchor := fun _ => none,
      handle := fun _ => .blank, policy := none, site := none,
      ctl := ⟨0,0,0,0,0,false,⟨.alice,0⟩,⟨.bob,0⟩⟩ }
  let .ok pair := r | throw (IO.userError "provisioning failed")
  IO.println s!"{pair}{showWorld w}"
  let mut p : Process := ⟨w.lost,false⟩
  for line in rest do
    let [cmd,coins,tokens] := line.splitOn "|" | throw (IO.userError "line")
    let some c := parseCommand pair (cmd.splitOn " ") | throw (IO.userError ("command " ++ cmd))
    let (q,x) := p.next profile6 c (environment coins tokens)
    p := q
    IO.println s!"{showResult x} live={bit p.live}{showWorld p.world}"
