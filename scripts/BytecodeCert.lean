/-
Search for certificates (not trusted, used by the generator only) and diagnostics.
-/
import PyBC.Check
import Std.Data.HashMap
set_option autoImplicit false
namespace PyBC.Cert

deriving instance Repr for Const, Consts
deriving instance Repr for BinOp
deriving instance Repr for CmpOp
deriving instance Repr for Op
deriving instance Repr for PMic
deriving instance Repr for LMic
deriving instance Repr for Mic
deriving instance Repr for Hd
deriving instance Repr for Ins

structure Pt where
  pc : Nat
  lbl : Nat
  mask : Nat

/-- `code[l]` is the instruction at position `l`; position 0 is the end. -/
def skipA (code : Array Ins) : Nat → Nat → Nat
  | 0, l => l
  | f + 1, l =>
    match code[l]? with
    | some ⟨.pur .jmp, t, _⟩ => skipA code f t
    | _ => l

structure Res where
  jumps : List Pt := []
  next : Option Pt := none

def fail {A : Type} (pc l : Nat) (code : Array Ins) (why : String) (m : List Mic) :
    Except String A :=
  let ctx := (List.range 4).map fun i =>
    let j := l - i
    (toString j ++ ": " ++ (match code[j]? with | some i => (repr i).pretty 200 | none => "end"))
  .error s!"{why} at unit {pc}: captured {(repr m).pretty 200}\n    compiled {"\n             ".intercalate ctx}"

def one (c : Code) (code : Array Ins) (table : List Entry) (pt : Pt) : Except String Res := do
  match c.decode pt.pc with
  | none => .error s!"undecodable unit {pt.pc} (opcode {c.opAt pt.pc} {c.argAt pt.pc})"
  | some i =>
    let mut l := pt.lbl
    let mut mask := pt.mask
    let mut res : Res := {}
    let h2 := findHandler table i.pos
    for m in i.ms do
      l := skipA code 50 l
      let some b := code[l]? | fail i.pos l code "end" i.ms
      if l = 0 then fail i.pos l code "end" i.ms
      let hd (mask : Nat) (res : Res) : Except String Res := do
        match h2, b.h with
        | none, none => return res
        | some x, some y =>
          if x.depth = y.depth && x.lasti = y.lasti then
            return {res with jumps := ⟨x.lbl, y.lbl, mask⟩ :: res.jumps}
          else fail i.pos l code s!"handler {(repr x).pretty 200}" i.ms
        | _, _ => fail i.pos l code s!"handler {(repr h2).pretty 200}" i.ms
      match m, b.m with
      | .loc a s, .loc a' x =>
        match matchLoc c.slots mask a s a' x with
        | none => fail i.pos l code s!"local (mask {mask})" i.ms
        | some mask' =>
          unless (match a with | .set | .clear | .mkCell | .setDeref | .fast => true | _ => false) do
            res ← hd mask res
          mask := mask'
          l := l - 1
      | .pur (.pjump a), .pur (.pjump b') =>
        if a = b' then
          res := {res with jumps := ⟨i.tgt, b.tgt, mask⟩ :: res.jumps}
          l := l - 1
        else
          res := {res with jumps := ⟨i.tgt, l - 1, mask⟩ :: res.jumps}
          l := b.tgt
      | .pur .forIter, .pur .forIter =>
        res := {res with jumps := ⟨i.tgt, b.tgt, mask⟩ :: res.jumps}
        res ← hd mask res
        l := l - 1
      | .pur a, .pur a' =>
        if a.beq a' then
          unless quietMic a do res ← hd mask res
          if lastMic a then return res
          l := l - 1
        else fail i.pos l code "operation" i.ms
      | _, _ => fail i.pos l code "operation" i.ms
    return {res with next := some ⟨i.nxt, l, mask⟩}

partial def explore (c : Code) (code : Array Ins) (table : List Entry)
    (known : Std.HashMap Nat (Nat × Nat)) (heads : Std.HashMap Nat Unit) (todo : List Pt) :
    Except String (Std.HashMap Nat (Nat × Nat) × Std.HashMap Nat Unit) := do
  match todo with
  | [] => return (known, heads)
  | pt :: todo =>
    let pc := quiet c 4 pt.pc
    let l := skipA code 50 pt.lbl
    let go (mask : Nat) := do
      let r ← one c code table ⟨pc, l, mask⟩
      let heads := r.jumps.foldl (fun hs j => hs.insert (quiet c 4 j.pc) ()) heads
      let heads := match r.next with
        | some q => if quiet c 4 q.pc = q.pc then heads else heads.insert (quiet c 4 q.pc) ()
        | none => heads
      explore c code table (known.insert pc (l, mask)) heads (r.next.toList ++ r.jumps ++ todo)
    match known[pc]? with
    | none => go pt.mask
    | some (l', mask') =>
      if l' ≠ l then
        fail pc l code s!"unit {pc} corresponds to two positions, {l'} and {l}" []
      else if mask' &&& pt.mask = mask' then explore c code table known heads todo
      else go (mask' &&& pt.mask)

partial def segLen (c : Code) (heads : Std.HashMap Nat Unit) (pc n : Nat) : Nat :=
  if n > 0 && heads.contains pc then n
  else match c.decode pc with
    | none => n
    | some i =>
      match i.ms with
      | [] => segLen c heads i.nxt (n + 1)
      | [.pur .jmp] => segLen c heads i.tgt (n + 1)
      | ms => if ms.any (fun | .pur a => lastMic a | _ => false) then n + 1
              else segLen c heads i.nxt (n + 1)

def find (c : Code) (C : Cd) : Except String (List Seg) := do
  let code := C.reverse.toArray
  let code := #[(⟨.pur .jmp, 0, none⟩ : Ins)] ++ code
  let table := c.table
  let start := quiet c 4 0
  let (known, heads) ← explore c code table {} (({} : Std.HashMap Nat Unit).insert start ())
    [⟨0, C.length, c.mask0⟩]
  let segs := (heads.toList.map (·.1)).filterMap fun pc =>
    known[pc]?.map fun (l, m) => (⟨pc, l, m, segLen c heads pc 0⟩ : Seg)
  return (segs.toArray.qsort (·.pc < ·.pc)).toList

def report (name : String) (src : Src) (cx : Around) (c : Code) : IO Unit := do
  let C := src.compile cx
  match find c C with
  | .error e => IO.println s!"BAD {name}: {e}"
  | .ok segs =>
    let ok := checkSegs c C C.length c.table segs c.mask0
    let side := nodup c.slots && c.slots.take c.nargs == src.params &&
      c.slots.drop (c.slots.length - c.nfree) == src.closure cx.outer &&
      c.nargs + c.nfree ≤ c.slots.length
    IO.println s!"{if ok && side then "OK" else "NO"} {name} {ok} {side} {C.length} {segs.length}"
    IO.println s!"SEGS {name} {segs.map fun s => [s.pc, s.lbl, s.mask, s.cnt]}"

end PyBC.Cert
