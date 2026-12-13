import Lean
import IdealCrypto
import WegmanCarter
import PublicKeyGrowth
import Multipath
import Necessity
import Counting
import AuthenticatedRound
import KeyGrowth
import KeyUse
import Pairing
import PublicDiscussion
import PublicUse
import Bootstrap
import Confirmation
import ConfirmUse
import TotalBounds
import Reveal
import RevealConfirm
import Interleave
import PacketLoss
import Threshold
import Retry
import RetryData
import Resume
import Fidelity
import Devices
import PilotWire
import Toeplitz
import Records
import Defer
import Publish
import LateAck
import Probe
import Await
import Veil
import Conceal
import Frames
import Carry
import Supply
import Agree
import Stage
import Chain
import Transfer
import Rule
import Ticket
import Rollover
import ChainBad
import Adaptive
import Compose
import Spare
import Handout
import Recall
import Late
import LateAcc
import Routes
import Settle
import Known
import Joint
import Mark
import Ask
import Fresh
import FreshTwo
import FreshMade
import JointTwo
import JointChain
import Receiver
import Landing
import Attempt
import Stray
import Trace
import Foreign
import FirstSeen
import ForeignBound
import TargetBound
import RootPair
import PairLimit
import RootFeedback
import StrictReport
import Boundaries
import TripleBound
import Octet

/-!
# Axiom audit

Building this module fails if any project declaration depends on an axiom outside the
standard Lean set: `propext`, `Classical.choice`, `Quot.sound`.

An unfinished proof is caught too: it becomes a dependency on `sorryAx`.
`native_decide` is caught through `Lean.ofReduceBool`, and custom `axiom`s directly.

A new project module is added in three places: in the `import` above, in `projectModules` below
and in `lakefile.toml`.
-/

open Lean Elab Command

/-- The modules checked by the audit. -/
def projectModules : List Name :=
  [`IdealCrypto, `WegmanCarter, `PublicKeyGrowth, `Multipath, `Necessity, `Counting,
    `AuthenticatedRound, `KeyGrowth, `KeyUse, `Pairing, `PublicDiscussion, `PublicUse,
    `Bootstrap, `Confirmation, `ConfirmUse, `TotalBounds, `Reveal,
    `RevealConfirm, `Interleave, `PacketLoss, `Threshold, `Retry,
    `RetryData, `Resume, `Fidelity, `Devices, `PilotWire, `Toeplitz,
    `Records, `Defer, `Publish, `LateAck, `Probe, `Await, `Veil,
    `Conceal, `Frames, `Carry, `Supply, `Agree, `Stage, `Chain, `Transfer, `Rule, `Ticket,
    `Rollover, `ChainBad, `Adaptive, `Compose, `Spare, `Handout, `Recall, `Late,
    `LateAcc, `Routes, `Settle, `Known, `Joint, `Mark, `Ask, `Fresh, `FreshTwo, `FreshMade, `JointTwo, `JointChain,
    `Receiver, `Landing, `Attempt, `Stray, `Trace, `Foreign, `FirstSeen, `ForeignBound,
    `TargetBound, `RootPair, `PairLimit, `RootFeedback,
    `StrictReport, `Boundaries, `TripleBound, `Octet]

/-- The allowed axioms. The list is not extended. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- All declarations from the project modules, including auxiliary ones. -/
def projectConstants (env : Environment) : Array (Name × ConstantInfo) :=
  env.constants.fold (init := #[]) fun acc name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if projectModules.contains env.header.moduleNames[idx.toNat]! then acc.push (name, info)
      else acc
    | none => acc

elab "#audit_axioms" : command => do
  let env ← getEnv
  let consts := projectConstants env
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (name, _) in consts do
    let axs ← liftCoreM (collectAxioms name)
    for a in axs do
      unless used.contains a do used := used.push a
    let extra := axs.filter fun a => !allowedAxioms.contains a
    unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    throwError "Audit failed. Declarations with non-standard axioms: {bad}"
  if consts.isEmpty then
    throwError "The audit found no declarations: check `projectModules`."
  logInfo m!"Audit passed: {consts.size} declarations, axioms used: {used}"

#audit_axioms
