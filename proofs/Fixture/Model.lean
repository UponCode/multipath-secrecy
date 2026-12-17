import Fixture.Eval
import Fixture.Xor
import Registry
set_option autoImplicit false
namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

/-!
A reference description of the honest run of the fixed client, place by place.
Each step lemma says: if the process is described by one snapshot, the translated
controller answers the next command of the fixture with the stated output and the
process is described by the next snapshot.
-/

abbrev C6 := _root_.profile6
abbrev nd := Dispatch.Fixture.newDev

def handleOf (s : Store) (pending : List (Nat × Material)) : Handle :=
  ⟨s.role,s.dev.label,s.dev.depth,s.dev.roundKey,s.dev.dataKey,s.dev.startCap,s.dev.sessionCap,
    s.generation,s.mark,s.identity,s.dev.closed,s.dev.locked,s.dev.abandoned,pending⟩

/-- The places of one epoch `e` and of its successor. -/
structure Snap where
  live : Bool
  pol : Option Policy
  site : Option SiteRow
  ctl : Option Control
  a : Option Store
  b : Option Store
  aa : Option (Nat × Nat)
  ab : Option (Nat × Nat)
  ha : Handle
  hb : Handle
  a' : Option Store
  b' : Option Store
  aa' : Option (Nat × Nat)
  ab' : Option (Nat × Nat)
  ga' : Option (Option Store)
  gb' : Option (Option Store)
  gaa' : Option (Nat × Nat)
  gab' : Option (Nat × Nat)
  ha' : Handle
  hb' : Handle

/-- The process is described by the snapshot. -/
def Desc (e : Nat) (s : Snap) (p : Process) : Prop :=
  p.live = s.live ∧ p.world.policy = s.pol ∧ p.world.site = s.site ∧
  (∀ c, s.ctl = some c → p.world.ctl = c) ∧
  p.world.store ⟨.alice,e⟩ = s.a ∧ p.world.store ⟨.bob,e⟩ = s.b ∧
  p.world.anchor ⟨.alice,e⟩ = s.aa ∧ p.world.anchor ⟨.bob,e⟩ = s.ab ∧
  p.world.handle ⟨.alice,e⟩ = s.ha ∧ p.world.handle ⟨.bob,e⟩ = s.hb ∧
  p.world.store ⟨.alice,e+1⟩ = s.a' ∧ p.world.store ⟨.bob,e+1⟩ = s.b' ∧
  p.world.anchor ⟨.alice,e+1⟩ = s.aa' ∧ p.world.anchor ⟨.bob,e+1⟩ = s.ab' ∧
  p.world.staged ⟨.alice,e+1⟩ = s.ga' ∧ p.world.staged ⟨.bob,e+1⟩ = s.gb' ∧
  p.world.stagedAnchor ⟨.alice,e+1⟩ = s.gaa' ∧ p.world.stagedAnchor ⟨.bob,e+1⟩ = s.gab' ∧
  p.world.handle ⟨.alice,e+1⟩ = s.ha' ∧ p.world.handle ⟨.bob,e+1⟩ = s.hb'

/-- Places of later epochs are empty. -/
def Rest (e : Nat) (p : Process) : Prop :=
  ∀ q : Ref, e+2 ≤ q.index → p.world.store q = none ∧ p.world.staged q = none ∧
    p.world.anchor q = none ∧ p.world.stagedAnchor q = none

def markOf (s : Option Store) : Nat := (s.map (·.mark)).getD 0

/-- Controller.publish after the operation: marks, staged stamp, registry row. -/
def publish (s : Snap) (serial stamp : Nat) : Snap :=
  let pol := s.pol.map fun p =>
    { p with serial := serial, sender := markOf s.a, receiver := markOf s.b,
             prior := p.pending, pending := stamp }
  let site := s.site.map fun r =>
    { r with serial := serial, sender := markOf s.a, receiver := markOf s.b, stamp := stamp }
  let ctl := s.ctl.map fun c => { c with stamp := stamp }
  { s with pol := pol, site := site, ctl := ctl }

def bump (s : Store) : Store := {s with mark := s.mark + 1}
def anc (s : Store) : Nat × Nat := (s.identity,s.mark)

/-- Controller.__init__: both stores opened, the owner claimed, the first publication. -/
def opened (e owner stamp : Nat) (s : Snap) : Snap :=
  let a := s.a.map fun x => {x with mark := x.mark + 1, generation := x.generation + 1}
  let b := s.b.map fun x => {x with mark := x.mark + 1, generation := x.generation + 1}
  let label := (s.pol.map (·.label)).getD 0
  let serial := (s.pol.map (·.serial)).getD 0
  let old := (s.site.map (·.stamp)).getD 0
  let ha := (a.map (fun x => handleOf x [])).getD Handle.blank
  let hb := (b.map (fun x => handleOf x [])).getD Handle.blank
  let site := s.site.map (fun r => {r with owner := owner})
  let ctl : Control := ⟨1,label,e,owner,old,false,⟨.alice,e⟩,⟨.bob,e⟩⟩
  let t : Snap :=
    { s with live := true, a := a, b := b, aa := a.map anc, ab := b.map anc,
             ha := ha, hb := hb, site := site, ctl := some ctl }
  publish t serial stamp

def started (i : Nat) (x : Bytes) (serial stamp : Nat) (s : Snap) : Snap :=
  match s.a with
  | none => s
  | some sa =>
    let pad := (Sql.value sa.dev.masks i).getD []
    let a := bump {sa with dev := Spec.start C6 sa.dev i pad x}
    let t : Snap := { s with a := some a, aa := some (anc a), ha := handleOf a [(i,Spec.cut (slice x 0 1088))] }
    publish t serial stamp

def received (i : Nat) (x : Bytes) (serial stamp : Nat) (s : Snap) : Snap :=
  match s.b with
  | none => s
  | some sb =>
    let pad := (Sql.value sb.dev.masks i).getD []
    let raw := slice x 0 1088
    let b := bump {sb with dev := (Spec.receive C6 sb.dev i raw (C6.roundTag sb.dev.roundKey pad raw)).2}
    let t : Snap := { s with b := some b, ab := some (anc b), hb := handleOf b [] }
    publish t serial stamp

def finished (i : Nat) (x : Bytes) (serial stamp : Nat) (s : Snap) : Snap :=
  match s.a with
  | none => s
  | some sa =>
    let m := Spec.cut (slice x 0 1088)
    let a := bump {sa with dev := (Spec.finish sa.dev (some m) i m.ack).2}
    let t : Snap := { s with a := some a, aa := some (anc a), ha := handleOf a [] }
    publish t serial stamp

/-- Controller.release of the names 12 and 13: both stores give up the blocks, the
registry records the names, then the publication. -/
def released (e serial stamp : Nat) (s : Snap) : Snap :=
  match s.a, s.b with
  | some sa, some sb =>
    let a := bump {sa with dev := Spec.take sa.dev [12,13]}
    let b := bump {sb with dev := Spec.take sb.dev [12,13]}
    let site := s.site.map (fun r => {r with spent := [(e,12),(e,13)] ++ r.spent})
    let t : Snap :=
      { s with a := some a, b := some b, aa := some (anc a), ab := some (anc b),
               ha := handleOf a [], hb := handleOf b [], site := site }
    publish t serial stamp
  | _, _ => s

/-- The batch of names 12 and 13 that Alice's store gives out. -/
def batchOf (s : Snap) (e : Nat) : Batch :=
  let c (n : Nat) := ((s.a.bind fun x => Sql.value x.dev.chunks n)).getD []
  ⟨24+e,e,[12,13],keyIds (24+e) [12,13],pieces (c 12) ++ pieces (c 13)⟩

/-- Controller.offer: Alice seals the ticket from blocks 8 to 11, writes her successor
store under the next name and closes her store. -/
def offered (e serial id stamp : Nat) (s : Snap) : Snap :=
  match s.a with
  | none => s
  | some sa =>
    let c (n : Nat) := (Sql.value sa.dev.chunks n).getD []
    let doc := Spec.ticket C6 sa.dev (c 11)
    let a := bump (bump {sa with dev := Spec.closing sa.dev true doc ⟨.alice,e+1⟩})
    let a' : Store := ⟨.alice,Spec.heir C6 sa.dev (c 8) (c 9) (c 10) .alice,0,0,id,none⟩
    let t : Snap :=
      { s with a := some a, aa := some (anc a), ha := handleOf a [], a' := some a', aa' := some (id,0) }
    publish t serial stamp

/-- The ticket of an epoch with label `lab`, sealed under the carrier block `c11`. -/
def tick (seed : Bytes) (lab : Nat) (c11 : Bytes) : Bytes :=
  C6.ticket .alice (slice seed 0 1040) lab (lab+1) [8,9,10] 11 c11

def ticketOf (s : Snap) : Bytes :=
  match s.a with
  | none => []
  | some sa => Spec.ticket C6 sa.dev ((Sql.value sa.dev.chunks 11).getD [])

/-- Controller.rotate: Bob checks the ticket against his own blocks, writes his successor
and closes; both successors are opened, Alice's with the receipt, and the policy moves to
the next epoch. -/
def rotated (e serial idb stamp : Nat) (s : Snap) : Snap :=
  match s.a', s.b with
  | some sa', some sb =>
    let c (n : Nat) := (Sql.value sb.dev.chunks n).getD []
    let receipt := Spec.receipt C6 sb.dev (c 8) (c 9) (c 10)
    let b := bump (bump (bump {sb with dev := Spec.closing {sb.dev with phase := 1} false receipt ⟨.bob,e+1⟩}))
    let a' : Store := {sa' with mark := 2, generation := 1, dev := {sa'.dev with opening := none, locked := false}}
    let b' : Store := ⟨.bob,{Spec.heir C6 sb.dev (c 8) (c 9) (c 10) .bob with phase := 0},2,1,idb,none⟩
    let pol := s.pol.map fun p =>
      { p with epoch := e+1, serial := serial, label := sa'.dev.label, left := sa'.identity, right := idb,
               sender := 2, receiver := 2, prior := p.pending, pending := stamp }
    let site := s.site.map fun r =>
      { r with epoch := e+1, serial := serial, sender := 2, receiver := 2, stamp := stamp }
    let ctl := s.ctl.map fun c => { c with stamp := stamp }
    { s with b := some b, ab := some (anc b), hb := handleOf b [], a' := some a', aa' := some (anc a'),
             b' := some b', ab' := some (anc b'), ha' := Handle.blank, hb' := Handle.blank,
             pol := pol, site := site, ctl := ctl }
  | _, _ => s

/-- The process is lost at a close: no memory, no live controller. -/
def closed (s : Snap) : Snap :=
  { s with live := false, ha := Handle.blank, hb := Handle.blank, ha' := Handle.blank, hb' := Handle.blank }

/-- The epoch boundary after provisioning. -/
def boot (seed : Bytes) : Snap where
  live := false
  pol := some ⟨1,1,2,0,0,false,24,2,3,1,1,1,4⟩
  site := some ⟨1,24,27,0,0,1,1,false,0,4,[]⟩
  ctl := none
  a := some ⟨.alice,nd seed 24 0 .alice none,1,1,2,none⟩
  b := some ⟨.bob,nd seed 24 0 .bob none,1,1,3,none⟩
  aa := some (2,1)
  ab := some (3,1)
  ha := .blank
  hb := .blank
  a' := none
  b' := none
  aa' := none
  ab' := none
  ga' := none
  gb' := none
  gaa' := none
  gab' := none
  ha' := .blank
  hb' := .blank

/-- The epoch boundary after a rotation and a close. -/
def bound (e : Nat) (seed : Bytes) (ia ib prior pend own : Nat) (spent : List (Nat × Nat)) : Snap where
  live := false
  pol := some ⟨1,1,2,e,21*e,false,24+e,ia,ib,2,2,prior,pend⟩
  site := some ⟨1,24,27,e,21*e,2,2,false,own,pend,spent⟩
  ctl := none
  a := some ⟨.alice,nd seed (24+e) e .alice none,2,1,ia,none⟩
  b := some ⟨.bob,nd seed (24+e) e .bob none,2,1,ib,none⟩
  aa := some (ia,2)
  ab := some (ib,2)
  ha := .blank
  hb := .blank
  a' := none
  b' := none
  aa' := none
  ab' := none
  ga' := none
  gb' := none
  gaa' := none
  gab' := none
  ha' := .blank
  hb' := .blank

def envAt (n : Nat) (coins : List Bytes) : Env := {Dispatch.Fixture.env n with coins := coins}

def req (e j : Nat) : Loose Request :=
  .val ⟨.val 1,.val 1,.val 2,.val (e : Int),.val ((21*e+j : Nat) : Int)⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
