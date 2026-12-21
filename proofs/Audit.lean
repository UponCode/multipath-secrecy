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
import Refresh
import RenewWire
import ReserveView
import Returns
import Frontier
import TransitFlow
import Ledger
import DualView
import FreshOutputs
import TransitDemo
import DeferredAck
import LaterGuess
import Matching
import RoutePair
import PostNetwork
import JointIssue
import JointPrivacy
import RiskLimit
import PostTrials
import KeyPieces
import SplitTapeLaw
import LivePolicy
import LiveBudget
import LiveNetwork
import LivePrivacy
import FreshWire
import LiveUse
import Onward
import OnwardNet
import OnwardPrivacy
import OnwardWire
import Admission
import CommonTrace
import Redraw
import Unseen
import Epochs
import ReserveCut
import Escrow
import Lifetime
import LifetimeWire
import ControlCost
import MaterialCut
import NamedReserve
import ClosedStage
import Combined
import Certified
import ControlBytes
import StreamDraw
import StreamSelect
import StreamTicket
import StreamRound
import StreamMix
import StreamLifetime
import StreamBridge
import StreamFence
import StreamAccounting
import StreamRules
import StreamMachine
import StreamPublication
import StreamCommit
import RuleSemantics
import StreamReturn
import HostRuntime
import HostStore
import HostSource
import HostLogic
import HostProvision
import HostDevice
import HostSpec
import HostRelation
import HostRounds
import HostAnswer
import HostIssue
import HostSite
import HostControl
import HostRelease
import HostFiles
import HostHandoff
import HostTake
import HostOpen
import HostSuccessor
import HostRotate
import HostSteady
import HostConstruct
import HostHistory
import HostBase
import HostClaims
import HostChance
import HostGame
import JournalGame
import Dispatcher
import Online
import Six
import Launch
import Registry
import Fixture
import Fixture.Eval
import Fixture.Xor
import Fixture.Model
import Fixture.Slices
import Fixture.Steps
import Fixture.EvalL
import Fixture.E0S
import Fixture.E0P0
import Fixture.E0P1
import Fixture.E0P2
import Fixture.E0P3
import Fixture.E0P4
import Fixture.E0P5
import Fixture.E0
import Fixture.E1S
import Fixture.E1P0
import Fixture.E1P1
import Fixture.E1P2
import Fixture.E1P3
import Fixture.E1P4
import Fixture.E1P5
import Fixture.E1
import Fixture.E2S
import Fixture.E2P0
import Fixture.E2P1
import Fixture.E2P2
import Fixture.E2P3
import Fixture.E2P4
import Fixture.E2P5
import Fixture.E2
import Fixture.E3S
import Fixture.E3P0
import Fixture.E3P1
import Fixture.E3P2
import Fixture.E3P3
import Fixture.E3P4
import Fixture.E3P5
import Fixture.E3
import Fixture.BootF
import Fixture.Game
import Fixture.GameRun
import Fixture.GamePlan
import Fixture.GameEpoch
import Fixture.Bridge
import Fixture.Outs
import Fixture.SimBase
import Fixture.Bnd0
import Fixture.Bnd1
import Fixture.Bnd2
import Fixture.SimStep
import Fixture.SimAll
import Fixture.HostAll
import Fixture.GameOk
import Fixture.FixAll
import Fixture.Link
import Fixture.Numbers
import Fixture.Status
import Fixture.NBase
import Fixture.NClient
import Fixture.NStep0
import Fixture.NStep1
import Fixture.NStep2
import Fixture.NStep3
import Fixture.NStep4
import Fixture.NStep5
import Fixture.NLast
import Fixture.NBoot
import Fixture.NChain
import Fixture.NEpoch
import Fixture.NEpochL
import Fixture.NHost
import Fixture.NGame
import Fixture.NSim
import Fixture.NFinal
import Fixture.NStatus
import Python
import Python.Sem
import Python.Lawful
import Python.Enc
import Python.Simp
import Python.Natural
import Python.Keep
import Python.Worlds
import Python.Kept
import Python.Rows
import Python.Ast
import Python.Leaves
import Python.Step
import Python.Start
import Python.Status
import Python.StatusBob
import Python.CoreStart
import Python.Witness
import Python.WitnessCall
import Python.Authorize
import Python.ControllerStart
import Python.Tree
import Python.Records
import Python.Methods.ControllerLemmas
import Python.Methods.Controller_agree
import Python.Methods.Controller_close
import Python.Methods.Controller_commit
import Python.Methods.Controller_fail
import Python.Methods.Controller_finish
import Python.Methods.Controller_history
import Python.Methods.Controller_matches
import Python.Methods.Controller_offer
import Python.Methods.Controller_open
import Python.Methods.Controller_publish
import Python.Methods.Controller_receive
import Python.Methods.Controller_recoverPrefix
import Python.Methods.Controller_revoke
import Python.Methods.Controller_rotate
import Python.Methods.Controller_select
import Python.Methods.Controller_settle
import Python.Methods.Controller_stage
import Python.Methods.CoreLemmas
import Python.Methods.Core_activate
import Python.Methods.Core_active
import Python.Methods.Core_fence
import Python.Methods.Core_fetchLocal
import Python.Methods.Core_finish
import Python.Methods.Core_issueLocal
import Python.Methods.Core_offerRotation
import Python.Methods.Core_open
import Python.Methods.Core_prepareRotation
import Python.Methods.Core_receive
import Python.Methods.Core_resume
import Python.Methods.Core_rotationAllowed
import Python.Methods.Core_settle
import Python.Methods.Core_settled
import Python.Methods.Core_stream
import Python.Methods.Core_takeRotation
import Python.Methods.EndpointLemmas
import Python.Methods.Endpoint_confirm
import Python.Methods.Endpoint_finish
import Python.Methods.Endpoint_grant
import Python.Methods.Endpoint_handOver
import Python.Methods.Endpoint_newStore
import Python.Methods.Endpoint_takeOver
import Python.Methods.HandoffLemmas
import Python.Methods.Endpoint_open
import Python.Methods.Endpoint_openWithReceipt
import Python.Methods.Endpoint_paths
import Python.Methods.Endpoint_receiveRound
import Python.Methods.Endpoint_released
import Python.Methods.Endpoint_remember
import Python.Methods.Endpoint_samePlace
import Python.Methods.Endpoint_sessionLimits
import Python.Methods.Endpoint_streamAnswer
import Python.Methods.Endpoint_streamReceive
import Python.Methods.Endpoint_successor
import Python.Methods.Endpoint_sweep
import Python.Methods.Endpoint_takeChunk
import Python.Methods.create
import Python.Methods.localBatch
import Python.Methods.marksOf
import Python.Methods.parseFrame
import Python.Methods.provision
import Python.Methods.provisionPair
import Python.Methods.reserve
import Python.LedgerCalls
import Python.SettleApply
import Python.Guard
import Python.Program
import Python.StatusKey
import Python.KeepStarts
import Python.PolicyKeep
import Python.FreshStep
import Python.ReachBound
import Python.FrameKeep
import Python.AuthPost
import Python.StatusFresh
import Python.StatusAny
import Python.AuthorizeAny
import Python.StartFresh
import Python.MethodsAny
import Python.Reachable
import Python.PyHistory
import Python.CommandKeep
import Python.CommandTrees
import Python.Joined.Whole
import Python.Joined.TraceAll
import Python.Joined.Live
import Python.Joined.Linked
import Python.SourceBindings
import Python.SourceContext
import Python.SourceRun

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
    `StrictReport, `Boundaries, `TripleBound, `Octet,
  `Refresh, `RenewWire, `ReserveView, `Returns, `Frontier,
  `TransitFlow, `Ledger, `DualView, `FreshOutputs, `TransitDemo,
  `DeferredAck, `LaterGuess, `Matching, `RoutePair, `PostNetwork,
  `JointIssue, `JointPrivacy, `RiskLimit, `PostTrials, `KeyPieces,
  `SplitTapeLaw, `LivePolicy, `LiveBudget, `LiveNetwork, `LivePrivacy, `FreshWire, `LiveUse,
    `Onward, `OnwardNet, `OnwardPrivacy, `OnwardWire, `Admission, `CommonTrace, `Redraw,
    `Unseen, `Epochs, `ReserveCut, `Escrow, `Lifetime, `LifetimeWire,
    `ControlCost, `MaterialCut, `NamedReserve, `ClosedStage, `Combined, `Certified, `ControlBytes,
    `StreamDraw, `StreamSelect, `StreamTicket, `StreamRound, `StreamMix,
    `StreamLifetime, `StreamBridge, `StreamFence, `StreamAccounting,
    `StreamRules, `StreamMachine, `StreamPublication, `StreamCommit, `RuleSemantics, `StreamReturn,
    `HostRuntime, `HostStore, `HostSource, `HostLogic, `HostProvision, `HostDevice, `HostSpec,
    `HostRelation, `HostRounds, `HostAnswer, `HostIssue, `HostSite, `HostControl,
    `HostRelease, `HostFiles, `HostHandoff, `HostTake, `HostOpen, `HostSuccessor,
    `HostRotate, `HostSteady, `HostConstruct, `HostHistory, `HostBase, `HostClaims, `HostChance,
    `HostGame, `JournalGame, `Dispatcher, `Online, `Six, `Launch, `Registry, `Fixture,
    `Fixture.Eval, `Fixture.Xor, `Fixture.Model, `Fixture.Slices, `Fixture.Steps, `Fixture.EvalL,
    `Fixture.E0S, `Fixture.E0P0, `Fixture.E0P1, `Fixture.E0P2, `Fixture.E0P3, `Fixture.E0P4,
    `Fixture.E0P5, `Fixture.E0, `Fixture.E1S, `Fixture.E1P0, `Fixture.E1P1, `Fixture.E1P2,
    `Fixture.E1P3, `Fixture.E1P4, `Fixture.E1P5, `Fixture.E1, `Fixture.E2S, `Fixture.E2P0,
    `Fixture.E2P1, `Fixture.E2P2, `Fixture.E2P3, `Fixture.E2P4, `Fixture.E2P5, `Fixture.E2,
    `Fixture.E3S, `Fixture.E3P0, `Fixture.E3P1, `Fixture.E3P2, `Fixture.E3P3, `Fixture.E3P4,
    `Fixture.E3P5, `Fixture.E3, `Fixture.BootF, `Fixture.Game, `Fixture.GameRun,
    `Fixture.GamePlan, `Fixture.GameEpoch, `Fixture.Bridge, `Fixture.Outs, `Fixture.SimBase,
    `Fixture.Bnd0, `Fixture.Bnd1, `Fixture.Bnd2, `Fixture.SimStep, `Fixture.SimAll,
    `Fixture.HostAll, `Fixture.GameOk, `Fixture.FixAll, `Fixture.Link, `Fixture.Numbers,
    `Fixture.Status, `Fixture.NBase, `Fixture.NClient, `Fixture.NStep0, `Fixture.NStep1, `Fixture.NStep2, `Fixture.NStep3, `Fixture.NStep4, `Fixture.NStep5, `Fixture.NLast, `Fixture.NBoot, `Fixture.NChain, `Fixture.NEpoch, `Fixture.NEpochL, `Fixture.NHost, `Fixture.NGame, `Fixture.NSim, `Fixture.NFinal, `Fixture.NStatus,
    `Python, `Python.Sem, `Python.Lawful, `Python.Enc, `Python.Simp, `Python.Natural, `Python.Keep, `Python.Worlds, `Python.Kept, `Python.Rows, `Python.Ast, `Python.Leaves, `Python.Step, `Python.Start, `Python.Status, `Python.StatusBob, `Python.CoreStart, `Python.Witness, `Python.WitnessCall, `Python.Authorize, `Python.ControllerStart, `Python.Tree,
    `Python.Records, `Python.Methods.ControllerLemmas, `Python.Methods.Controller_agree, `Python.Methods.Controller_close, `Python.Methods.Controller_commit, `Python.Methods.Controller_fail, `Python.Methods.Controller_finish, `Python.Methods.Controller_history, `Python.Methods.Controller_matches, `Python.Methods.Controller_offer, `Python.Methods.Controller_open, `Python.Methods.Controller_publish, `Python.Methods.Controller_receive, `Python.Methods.Controller_recoverPrefix, `Python.Methods.Controller_revoke, `Python.Methods.Controller_rotate, `Python.Methods.Controller_select, `Python.Methods.Controller_settle, `Python.Methods.Controller_stage, `Python.Methods.CoreLemmas, `Python.Methods.Core_activate, `Python.Methods.Core_active, `Python.Methods.Core_fence, `Python.Methods.Core_fetchLocal, `Python.Methods.Core_finish, `Python.Methods.Core_issueLocal, `Python.Methods.Core_offerRotation, `Python.Methods.Core_open, `Python.Methods.Core_prepareRotation, `Python.Methods.Core_receive, `Python.Methods.Core_resume, `Python.Methods.Core_rotationAllowed, `Python.Methods.Core_settle, `Python.Methods.Core_settled, `Python.Methods.Core_stream, `Python.Methods.Core_takeRotation, `Python.Methods.EndpointLemmas, `Python.Methods.Endpoint_confirm, `Python.Methods.Endpoint_finish, `Python.Methods.Endpoint_grant, `Python.Methods.Endpoint_handOver, `Python.Methods.Endpoint_newStore, `Python.Methods.Endpoint_takeOver, `Python.Methods.HandoffLemmas, `Python.Methods.Endpoint_open, `Python.Methods.Endpoint_openWithReceipt, `Python.Methods.Endpoint_paths, `Python.Methods.Endpoint_receiveRound, `Python.Methods.Endpoint_released, `Python.Methods.Endpoint_remember, `Python.Methods.Endpoint_samePlace, `Python.Methods.Endpoint_sessionLimits, `Python.Methods.Endpoint_streamAnswer, `Python.Methods.Endpoint_streamReceive, `Python.Methods.Endpoint_successor, `Python.Methods.Endpoint_sweep, `Python.Methods.Endpoint_takeChunk, `Python.Methods.create, `Python.Methods.localBatch, `Python.Methods.marksOf, `Python.Methods.parseFrame, `Python.Methods.provision, `Python.Methods.provisionPair, `Python.Methods.reserve,
    `Python.LedgerCalls, `Python.SettleApply, `Python.Guard, `Python.Program, `Python.StatusKey, `Python.KeepStarts,
    `Python.PolicyKeep,
    `Python.FreshStep, `Python.ReachBound, `Python.FrameKeep, `Python.AuthPost, `Python.StatusFresh, `Python.StatusAny, `Python.AuthorizeAny, `Python.StartFresh, `Python.MethodsAny, `Python.Reachable, `Python.PyHistory, `Python.CommandKeep, `Python.CommandTrees,
    `Python.Joined.Whole, `Python.Joined.TraceAll, `Python.Joined.Live, `Python.Joined.Linked,
    `Python.SourceBindings, `Python.SourceContext, `Python.SourceRun]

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

/-- The modules of the toolchain, by the first component of the name. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

elab "#audit_axioms" : command => do
  let env ← getEnv
  -- The list and the imports are the same set, so that no module is loaded and not checked, or
  -- listed and not loaded. That every file of `proofs/` is listed is checked in `scripts/check.sh`.
  let loaded := env.header.moduleNames.toList.filter fun (m : Name) => !toolchainRoots.contains m.getRoot
  let left := loaded.filter fun (m : Name) => !projectModules.contains m
  unless left.isEmpty do throwError "Imported but not in `projectModules`: {left}"
  let absent := projectModules.filter fun (m : Name) => !loaded.contains m
  unless absent.isEmpty do throwError "In `projectModules` but not imported: {absent}"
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
