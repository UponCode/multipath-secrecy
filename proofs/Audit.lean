import BCRun
import BCRun.Accepted
import BCRun.Answers
import BCRun.Args
import BCRun.Aside
import BCRun.AsideOpen
import BCRun.Attr
import BCRun.BatchUse
import BCRun.Block
import BCRun.Bytes
import BCRun.Call
import BCRun.Came
import BCRun.Cells
import BCRun.Comp
import BCRun.Config
import BCRun.Constants
import BCRun.Controller
import BCRun.CoreObj
import BCRun.Dict
import BCRun.Duo
import BCRun.End
import BCRun.Endpoint
import BCRun.Eval
import BCRun.Examples
import BCRun.Facts
import BCRun.Fast
import BCRun.FetchParts
import BCRun.FetchSearch
import BCRun.Few
import BCRun.Final.Clean
import BCRun.Final.Client
import BCRun.Final.Commands
import BCRun.Final.Counted
import BCRun.Final.Decisions
import BCRun.Final.Ended
import BCRun.Final.Exact
import BCRun.Final.Firm
import BCRun.Final.Fits
import BCRun.Final.Histories
import BCRun.Final.History
import BCRun.Final.Inert
import BCRun.Final.Known
import BCRun.Final.Labels
import BCRun.Final.LostAnswer
import BCRun.Final.Pad
import BCRun.Final.Released
import BCRun.Final.Rollover
import BCRun.Final.Score
import BCRun.Final.Show
import BCRun.Final.Smooth
import BCRun.Final.Stages
import BCRun.Final.Step
import BCRun.Final.Tight
import BCRun.Final.TightRules
import BCRun.Final.Unspoilt
import BCRun.Final.Vacant
import BCRun.Frame
import BCRun.Fuel
import BCRun.Gens2
import BCRun.Growth
import BCRun.Guard
import BCRun.Hex
import BCRun.History
import BCRun.Indoor
import BCRun.Keep
import BCRun.Keep3
import BCRun.Keys
import BCRun.Lib2
import BCRun.Lib3
import BCRun.Lib3b
import BCRun.Lists
import BCRun.Loads
import BCRun.Loop
import BCRun.Loose3
import BCRun.Mark
import BCRun.Marks
import BCRun.Near
import BCRun.Nested
import BCRun.OpenTree
import BCRun.Opened
import BCRun.Options
import BCRun.Pieces
import BCRun.Prim
import BCRun.Prims
import BCRun.Pure
import BCRun.Raw.activate
import BCRun.Raw.active
import BCRun.Raw.agree
import BCRun.Raw.anchored
import BCRun.Raw.authorize
import BCRun.Raw.children
import BCRun.Raw.close
import BCRun.Raw.commit
import BCRun.Raw.confirm
import BCRun.Raw.coreFinish
import BCRun.Raw.coreOpen
import BCRun.Raw.coreStart
import BCRun.Raw.create
import BCRun.Raw.ctlFinish
import BCRun.Raw.ctlNew
import BCRun.Raw.ctlOpen
import BCRun.Raw.ctlOpenParts
import BCRun.Raw.ctlReceive
import BCRun.Raw.ctlRecover
import BCRun.Raw.ctlSettle
import BCRun.Raw.ctlStart
import BCRun.Raw.epFinish
import BCRun.Raw.epOpen
import BCRun.Raw.epOpenAnchor
import BCRun.Raw.epOpenFlags
import BCRun.Raw.epOpenLedger
import BCRun.Raw.epOpenRead
import BCRun.Raw.epOpenReload
import BCRun.Raw.epOpenTail
import BCRun.Raw.fail
import BCRun.Raw.fence
import BCRun.Raw.fetchLocal
import BCRun.Raw.finish
import BCRun.Raw.floor
import BCRun.Raw.fromRaw
import BCRun.Raw.grant
import BCRun.Raw.handOver
import BCRun.Raw.handOverTail
import BCRun.Raw.history
import BCRun.Raw.identities
import BCRun.Raw.issueLocal
import BCRun.Raw.kept
import BCRun.Raw.live
import BCRun.Raw.localBatch
import BCRun.Raw.marksOf
import BCRun.Raw.matches
import BCRun.Raw.newStore
import BCRun.Raw.nextParent
import BCRun.Raw.offer
import BCRun.Raw.offerRotation
import BCRun.Raw.openWithReceipt
import BCRun.Raw.parseFrame
import BCRun.Raw.paths
import BCRun.Raw.prepareRotation
import BCRun.Raw.provision
import BCRun.Raw.provisionPair
import BCRun.Raw.provisionPairParts
import BCRun.Raw.provisionSeed
import BCRun.Raw.publish
import BCRun.Raw.receive
import BCRun.Raw.receiveRound
import BCRun.Raw.release
import BCRun.Raw.released
import BCRun.Raw.remember
import BCRun.Raw.reserve
import BCRun.Raw.resume
import BCRun.Raw.revoke
import BCRun.Raw.rotate
import BCRun.Raw.rotateIn
import BCRun.Raw.rotateWith
import BCRun.Raw.rotationAllowed
import BCRun.Raw.samePlace
import BCRun.Raw.select
import BCRun.Raw.sessionLimits
import BCRun.Raw.settle
import BCRun.Raw.settled
import BCRun.Raw.side
import BCRun.Raw.spendStart
import BCRun.Raw.stage
import BCRun.Raw.start
import BCRun.Raw.status
import BCRun.Raw.stream
import BCRun.Raw.streamAnswer
import BCRun.Raw.streamReceive
import BCRun.Raw.successor
import BCRun.Raw.sweep
import BCRun.Raw.takeChunk
import BCRun.Raw.takeMask
import BCRun.Raw.takeOver
import BCRun.Raw.takeOverBlock
import BCRun.Raw.takeOverParts
import BCRun.Raw.takeOverTail
import BCRun.Raw.takeOverTest
import BCRun.Raw.takeRotation
import BCRun.Raw.transition
import BCRun.Raw.wireId
import BCRun.Raw.witness
import BCRun.Raw.writeAnchor
import BCRun.ReadOnly
import BCRun.Reads
import BCRun.Rolled
import BCRun.Rough
import BCRun.Rows3
import BCRun.Rules
import BCRun.Run
import BCRun.Side
import BCRun.Sim
import BCRun.Slot
import BCRun.Sql
import BCRun.State
import BCRun.StatusBlock
import BCRun.StatusHost
import BCRun.StatusTree
import BCRun.StatusUse
import BCRun.StatusVals
import BCRun.Stay
import BCRun.Step
import BCRun.Stmt
import BCRun.Trans
import BCRun.Txn2
import BCRun.Value
import BCRun.WithCore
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
import HostTicket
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
import HostWidth
import HostSizes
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
import PyBC
import PyBC.Check
import PyBC.Compile
import PyBC.Correct
import PyBC.CorrectE
import PyBC.CorrectL
import PyBC.CorrectM
import PyBC.CorrectS
import PyBC.Eval
import PyBC.Gen.Controller_agree
import PyBC.Gen.Controller_authorize
import PyBC.Gen.Controller_close
import PyBC.Gen.Controller_commit
import PyBC.Gen.Controller_fail
import PyBC.Gen.Controller_finish
import PyBC.Gen.Controller_floor
import PyBC.Gen.Controller_history
import PyBC.Gen.Controller_matches
import PyBC.Gen.Controller_offer
import PyBC.Gen.Controller_open
import PyBC.Gen.Controller_publish
import PyBC.Gen.Controller_receive
import PyBC.Gen.Controller_recoverPrefix
import PyBC.Gen.Controller_release
import PyBC.Gen.Controller_revoke
import PyBC.Gen.Controller_rotate
import PyBC.Gen.Controller_select
import PyBC.Gen.Controller_settle
import PyBC.Gen.Controller_stage
import PyBC.Gen.Controller_start
import PyBC.Gen.Core_activate
import PyBC.Gen.Core_active
import PyBC.Gen.Core_fence
import PyBC.Gen.Core_fetchLocal
import PyBC.Gen.Core_finish
import PyBC.Gen.Core_issueLocal
import PyBC.Gen.Core_offerRotation
import PyBC.Gen.Core_open
import PyBC.Gen.Core_prepareRotation
import PyBC.Gen.Core_receive
import PyBC.Gen.Core_resume
import PyBC.Gen.Core_rotationAllowed
import PyBC.Gen.Core_settle
import PyBC.Gen.Core_settled
import PyBC.Gen.Core_side
import PyBC.Gen.Core_start
import PyBC.Gen.Core_status
import PyBC.Gen.Core_stream
import PyBC.Gen.Core_takeRotation
import PyBC.Gen.Core_transition
import PyBC.Gen.Endpoint_anchored
import PyBC.Gen.Endpoint_confirm
import PyBC.Gen.Endpoint_finish
import PyBC.Gen.Endpoint_grant
import PyBC.Gen.Endpoint_handOver
import PyBC.Gen.Endpoint_kept
import PyBC.Gen.Endpoint_live
import PyBC.Gen.Endpoint_newStore
import PyBC.Gen.Endpoint_nextParent
import PyBC.Gen.Endpoint_open
import PyBC.Gen.Endpoint_openWithReceipt
import PyBC.Gen.Endpoint_paths
import PyBC.Gen.Endpoint_receiveRound
import PyBC.Gen.Endpoint_released
import PyBC.Gen.Endpoint_remember
import PyBC.Gen.Endpoint_samePlace
import PyBC.Gen.Endpoint_sessionLimits
import PyBC.Gen.Endpoint_spendStart
import PyBC.Gen.Endpoint_start
import PyBC.Gen.Endpoint_step
import PyBC.Gen.Endpoint_streamAnswer
import PyBC.Gen.Endpoint_streamReceive
import PyBC.Gen.Endpoint_successor
import PyBC.Gen.Endpoint_sweep
import PyBC.Gen.Endpoint_takeChunk
import PyBC.Gen.Endpoint_takeMask
import PyBC.Gen.Endpoint_takeOver
import PyBC.Gen.Endpoint_writeAnchor
import PyBC.Gen.Table
import PyBC.Gen.Values
import PyBC.Gen.children
import PyBC.Gen.create
import PyBC.Gen.fromRaw
import PyBC.Gen.guarded
import PyBC.Gen.identities
import PyBC.Gen.localBatch
import PyBC.Gen.marksOf
import PyBC.Gen.parseFrame
import PyBC.Gen.provision
import PyBC.Gen.provisionPair
import PyBC.Gen.reserve
import PyBC.Gen.wireId
import PyBC.Gen.witness
import PyBC.Machine
import PyBC.Main
import PyBC.Pre
import PyBC.PreS
import PyBC.Sim
import PyBC.Sound
import PyBC.Steps
import PyBC.Syntax
import PyBC.Walk
import Python.SourceRun
import Python.Supported
import Python.Sizes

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
    `HostRelease, `HostFiles, `HostHandoff, `HostTake, `HostTicket, `HostOpen, `HostSuccessor,
    `HostRotate, `HostSteady, `HostConstruct, `HostHistory, `HostBase, `HostClaims, `HostChance,
    `HostGame, `HostWidth, `HostSizes, `JournalGame, `Dispatcher, `Online, `Six, `Launch, `Registry, `Fixture,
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
    `PyBC, `PyBC.Check, `PyBC.Compile, `PyBC.Correct, `PyBC.CorrectE, `PyBC.CorrectL, `PyBC.CorrectM, `PyBC.CorrectS, `PyBC.Eval, `PyBC.Gen.Controller_agree, `PyBC.Gen.Controller_authorize, `PyBC.Gen.Controller_close, `PyBC.Gen.Controller_commit, `PyBC.Gen.Controller_fail, `PyBC.Gen.Controller_finish, `PyBC.Gen.Controller_floor, `PyBC.Gen.Controller_history, `PyBC.Gen.Controller_matches, `PyBC.Gen.Controller_offer, `PyBC.Gen.Controller_open, `PyBC.Gen.Controller_publish, `PyBC.Gen.Controller_receive, `PyBC.Gen.Controller_recoverPrefix, `PyBC.Gen.Controller_release, `PyBC.Gen.Controller_revoke, `PyBC.Gen.Controller_rotate, `PyBC.Gen.Controller_select, `PyBC.Gen.Controller_settle, `PyBC.Gen.Controller_stage, `PyBC.Gen.Controller_start, `PyBC.Gen.Core_activate, `PyBC.Gen.Core_active, `PyBC.Gen.Core_fence, `PyBC.Gen.Core_fetchLocal, `PyBC.Gen.Core_finish, `PyBC.Gen.Core_issueLocal, `PyBC.Gen.Core_offerRotation, `PyBC.Gen.Core_open, `PyBC.Gen.Core_prepareRotation, `PyBC.Gen.Core_receive, `PyBC.Gen.Core_resume, `PyBC.Gen.Core_rotationAllowed, `PyBC.Gen.Core_settle, `PyBC.Gen.Core_settled, `PyBC.Gen.Core_side, `PyBC.Gen.Core_start, `PyBC.Gen.Core_status, `PyBC.Gen.Core_stream, `PyBC.Gen.Core_takeRotation, `PyBC.Gen.Core_transition, `PyBC.Gen.Endpoint_anchored, `PyBC.Gen.Endpoint_confirm, `PyBC.Gen.Endpoint_finish, `PyBC.Gen.Endpoint_grant, `PyBC.Gen.Endpoint_handOver, `PyBC.Gen.Endpoint_kept, `PyBC.Gen.Endpoint_live, `PyBC.Gen.Endpoint_newStore, `PyBC.Gen.Endpoint_nextParent, `PyBC.Gen.Endpoint_open, `PyBC.Gen.Endpoint_openWithReceipt, `PyBC.Gen.Endpoint_paths, `PyBC.Gen.Endpoint_receiveRound, `PyBC.Gen.Endpoint_released, `PyBC.Gen.Endpoint_remember, `PyBC.Gen.Endpoint_samePlace, `PyBC.Gen.Endpoint_sessionLimits, `PyBC.Gen.Endpoint_spendStart, `PyBC.Gen.Endpoint_start, `PyBC.Gen.Endpoint_step, `PyBC.Gen.Endpoint_streamAnswer, `PyBC.Gen.Endpoint_streamReceive, `PyBC.Gen.Endpoint_successor, `PyBC.Gen.Endpoint_sweep, `PyBC.Gen.Endpoint_takeChunk, `PyBC.Gen.Endpoint_takeMask, `PyBC.Gen.Endpoint_takeOver, `PyBC.Gen.Endpoint_writeAnchor, `PyBC.Gen.Table, `PyBC.Gen.Values, `PyBC.Gen.children, `PyBC.Gen.create, `PyBC.Gen.fromRaw, `PyBC.Gen.guarded, `PyBC.Gen.identities, `PyBC.Gen.localBatch, `PyBC.Gen.marksOf, `PyBC.Gen.parseFrame, `PyBC.Gen.provision, `PyBC.Gen.provisionPair, `PyBC.Gen.reserve, `PyBC.Gen.wireId, `PyBC.Gen.witness, `PyBC.Machine, `PyBC.Main, `PyBC.Pre, `PyBC.PreS, `PyBC.Sim, `PyBC.Sound, `PyBC.Steps, `PyBC.Syntax, `PyBC.Walk, 
    `Python.SourceBindings, `Python.SourceContext, `Python.SourceRun, `Python.Supported, `Python.Sizes,
    `BCRun, `BCRun.Accepted, `BCRun.Answers, `BCRun.Args, `BCRun.Aside, `BCRun.AsideOpen, `BCRun.Attr,
    `BCRun.BatchUse, `BCRun.Block, `BCRun.Bytes, `BCRun.Call, `BCRun.Came, `BCRun.Cells, `BCRun.Comp,
    `BCRun.Config, `BCRun.Constants, `BCRun.Controller, `BCRun.CoreObj, `BCRun.Dict, `BCRun.Duo, `BCRun.End,
    `BCRun.Endpoint, `BCRun.Eval, `BCRun.Examples, `BCRun.Facts, `BCRun.Fast, `BCRun.FetchParts,
    `BCRun.FetchSearch, `BCRun.Few, `BCRun.Final.Clean, `BCRun.Final.Client, `BCRun.Final.Commands,
    `BCRun.Final.Counted, `BCRun.Final.Decisions, `BCRun.Final.Ended, `BCRun.Final.Exact, `BCRun.Final.Firm,
    `BCRun.Final.Fits, `BCRun.Final.Histories, `BCRun.Final.History, `BCRun.Final.Inert, `BCRun.Final.Known,
    `BCRun.Final.Labels, `BCRun.Final.LostAnswer, `BCRun.Final.Pad, `BCRun.Final.Released,
    `BCRun.Final.Rollover, `BCRun.Final.Score, `BCRun.Final.Show, `BCRun.Final.Smooth, `BCRun.Final.Stages,
    `BCRun.Final.Step, `BCRun.Final.Tight, `BCRun.Final.TightRules, `BCRun.Final.Unspoilt,
    `BCRun.Final.Vacant, `BCRun.Frame, `BCRun.Fuel, `BCRun.Gens2, `BCRun.Growth, `BCRun.Guard, `BCRun.Hex,
    `BCRun.History, `BCRun.Indoor, `BCRun.Keep, `BCRun.Keep3, `BCRun.Keys, `BCRun.Lib2, `BCRun.Lib3,
    `BCRun.Lib3b, `BCRun.Lists, `BCRun.Loads, `BCRun.Loop, `BCRun.Loose3, `BCRun.Mark, `BCRun.Marks,
    `BCRun.Near, `BCRun.Nested, `BCRun.OpenTree, `BCRun.Opened, `BCRun.Options, `BCRun.Pieces, `BCRun.Prim,
    `BCRun.Prims, `BCRun.Pure, `BCRun.Raw.activate, `BCRun.Raw.active, `BCRun.Raw.agree, `BCRun.Raw.anchored,
    `BCRun.Raw.authorize, `BCRun.Raw.children, `BCRun.Raw.close, `BCRun.Raw.commit, `BCRun.Raw.confirm,
    `BCRun.Raw.coreFinish, `BCRun.Raw.coreOpen, `BCRun.Raw.coreStart, `BCRun.Raw.create,
    `BCRun.Raw.ctlFinish, `BCRun.Raw.ctlNew, `BCRun.Raw.ctlOpen, `BCRun.Raw.ctlOpenParts,
    `BCRun.Raw.ctlReceive, `BCRun.Raw.ctlRecover, `BCRun.Raw.ctlSettle, `BCRun.Raw.ctlStart,
    `BCRun.Raw.epFinish, `BCRun.Raw.epOpen, `BCRun.Raw.epOpenAnchor, `BCRun.Raw.epOpenFlags,
    `BCRun.Raw.epOpenLedger, `BCRun.Raw.epOpenRead, `BCRun.Raw.epOpenReload, `BCRun.Raw.epOpenTail,
    `BCRun.Raw.fail, `BCRun.Raw.fence, `BCRun.Raw.fetchLocal, `BCRun.Raw.finish, `BCRun.Raw.floor,
    `BCRun.Raw.fromRaw, `BCRun.Raw.grant, `BCRun.Raw.handOver, `BCRun.Raw.handOverTail, `BCRun.Raw.history,
    `BCRun.Raw.identities, `BCRun.Raw.issueLocal, `BCRun.Raw.kept, `BCRun.Raw.live, `BCRun.Raw.localBatch,
    `BCRun.Raw.marksOf, `BCRun.Raw.matches, `BCRun.Raw.newStore, `BCRun.Raw.nextParent, `BCRun.Raw.offer,
    `BCRun.Raw.offerRotation, `BCRun.Raw.openWithReceipt, `BCRun.Raw.parseFrame, `BCRun.Raw.paths,
    `BCRun.Raw.prepareRotation, `BCRun.Raw.provision, `BCRun.Raw.provisionPair,
    `BCRun.Raw.provisionPairParts, `BCRun.Raw.provisionSeed, `BCRun.Raw.publish, `BCRun.Raw.receive,
    `BCRun.Raw.receiveRound, `BCRun.Raw.release, `BCRun.Raw.released, `BCRun.Raw.remember,
    `BCRun.Raw.reserve, `BCRun.Raw.resume, `BCRun.Raw.revoke, `BCRun.Raw.rotate, `BCRun.Raw.rotateIn,
    `BCRun.Raw.rotateWith, `BCRun.Raw.rotationAllowed, `BCRun.Raw.samePlace, `BCRun.Raw.select,
    `BCRun.Raw.sessionLimits, `BCRun.Raw.settle, `BCRun.Raw.settled, `BCRun.Raw.side, `BCRun.Raw.spendStart,
    `BCRun.Raw.stage, `BCRun.Raw.start, `BCRun.Raw.status, `BCRun.Raw.stream, `BCRun.Raw.streamAnswer,
    `BCRun.Raw.streamReceive, `BCRun.Raw.successor, `BCRun.Raw.sweep, `BCRun.Raw.takeChunk,
    `BCRun.Raw.takeMask, `BCRun.Raw.takeOver, `BCRun.Raw.takeOverBlock, `BCRun.Raw.takeOverParts,
    `BCRun.Raw.takeOverTail, `BCRun.Raw.takeOverTest, `BCRun.Raw.takeRotation, `BCRun.Raw.transition,
    `BCRun.Raw.wireId, `BCRun.Raw.witness, `BCRun.Raw.writeAnchor, `BCRun.ReadOnly, `BCRun.Reads,
    `BCRun.Rolled, `BCRun.Rough, `BCRun.Rows3, `BCRun.Rules, `BCRun.Run, `BCRun.Side, `BCRun.Sim,
    `BCRun.Slot, `BCRun.Sql, `BCRun.State, `BCRun.StatusBlock, `BCRun.StatusHost, `BCRun.StatusTree,
    `BCRun.StatusUse, `BCRun.StatusVals, `BCRun.Stay, `BCRun.Step, `BCRun.Stmt, `BCRun.Trans, `BCRun.Txn2,
    `BCRun.Value, `BCRun.WithCore]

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
