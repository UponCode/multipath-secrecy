import Fixture.Steps
import Fixture.EvalL
set_option autoImplicit false

/-!
Symbolic description of one epoch of the fixed client on a pair provisioned with session
cap `cap`: the tactic `host_sym` (`host_lean` with linear arithmetic), the device `ndN`, the
boundary `boundG` with the store mark as a parameter, and the snapshots `ES0` to `ES23`
(`ESL21` to `ESL23` in the last epoch) after each command of epoch `e`, for any `e`.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

syntax "host_sym" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules
  | `(tactic| host_sym [$args,*]) => `(tactic| simp (config := {maxSteps := 50000000, arith := true}) [$args,*, parentLimit, idLimit, List.min?, Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.compile_correct,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.run,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.Term.read,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.receiveDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.answerDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.fenceDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.progressDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.batchDecision,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.publishDecision, Transfer.word_number, put_ne, put_same, put_put, World.lost, raise, access, look, find, durable, memory, coin, token, choice, Part.restore, transaction, cleanup, attempt, each, Loose.bad, Loose.is, mayRefuse, connection, mapEach, need, Loose.need, xorB, rule, attr, setAttr, self?, setSelf, dictSet, dictGet, dictPop, Sql.row, Sql.exec, Sql.dev, Sql.ask, Sql.setDev, Sql.guarded, Sql.value, Sql.without, Sql.names, Sql.ordered, Sql.insertRow, Sql.generation, Sql.mark, Sql.setMark, Sql.setGeneration, Sql.changed, Sql.mask, Sql.dropMask, Sql.chunk, Sql.dropChunk, Sql.addMasks, Sql.addChunk, Sql.addRecovery, Sql.dropRecovery, Sql.recovery, Sql.firstMask, Sql.application, Sql.whole, Sql.addRecord, Sql.setIntent, Sql.intent, Sql.heldSecret, readMark, replace, publishMark, peek, moveStaged, dropStaged, freshDevice, New.blank, New.create, New.part, New.tables, New.insert, New.anchor, New.remove, Policy.read, Policy.edit, Policy.guarded, Site.read, Site.edit, Site.spend, Endpoint.roundTag, Endpoint.verify, Sql.addRecoveryPair, keyIds, Sql.missing, twoFrames, goodName, nameOf, blockNames, samePosition, nextLabel, serialOf, closeHandle, clearControl, Policy.create, Site.addRange, wireId, parseFrame, children, fromRaw, Endpoint.reload, Endpoint.anchored, Endpoint.writeAnchor, Endpoint.step, Endpoint.kept, Endpoint.live, Endpoint.takeMask, Endpoint.takeChunk, Endpoint.grant, Endpoint.spendStart, Endpoint.released, Endpoint.nextParent, Endpoint.start, Endpoint.streamReceive, Endpoint.receiveRound, Endpoint.streamAnswer, Endpoint.confirm, Core.side, Core.transition, Core.rotationAllowed, Core.stream, Core.status, Core.active, Core.settled, Core.fence, Core.settle, localBatch, Core.issueLocal, Core.fetchLocal, Core.prepareRotation, Core.resume, Core.start, Core.receive, Core.finish, witness, identities, marksOf, Controller.close, Controller.floor, Controller.history, Controller.stage, Controller.commit, Controller.publish, Controller.guard, Controller.revoke, Controller.fail, Controller.authorize, Controller.start, Controller.receive, Controller.finish, Controller.settle, Controller.recoverPrefix, Controller.select, Controller.matches, Controller.agree, Controller.release, reserve, provision, create, Endpoint.remember, Endpoint.sweep, Endpoint.sessionLimits, Endpoint.open, Core.open, withCore, Controller.open, provisionPair, Endpoint.paths, Endpoint.newStore, Endpoint.finish, Endpoint.successor, Endpoint.samePlace, Endpoint.handOver, Endpoint.takeOver, Endpoint.openWithReceipt, Core.offerRotation, Core.takeRotation, Core.activate, Controller.offer, Controller.rotate, World.empty, range8, Stream.Dispatch.evaluate, Dispatch.lower, Option.filter, Commit.insertAll, range32, Execution.Boot.process, Dispatch.withSeed, Dispatch.Fixture.boot, Dispatch.Fixture.env, provisioned, Process.next, Command.run, List.map])

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

/-- A fresh profile-6 device with session cap `cap` (`Six.newDev` has cap 4). -/
def ndN (cap : Nat) (seed : Bytes) (lab depth : Nat) (role : Role) (o : Option Opening) :=
  {freshDevice seed lab depth 24 24 20 cap role o with phase := 0}

/-- An epoch boundary with the store mark `m` as a parameter: `m = 1` after provisioning,
`m = 2` after a rotation. -/
def boundG (cap e : Nat) (seed : Bytes) (ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) :
    Snap where
  live := false
  pol := some ⟨1,1,2,e,21*e,false,24+e,ia,ib,m,m,prior,pend⟩
  site := some ⟨1,24,23+cap,e,21*e,m,m,false,own,pend,spent⟩
  ctl := none
  a := some ⟨.alice,ndN cap seed (24+e) e .alice none,m,1,ia,none⟩
  b := some ⟨.bob,ndN cap seed (24+e) e .bob none,m,1,ib,none⟩
  aa := some (ia,m)
  ab := some (ib,m)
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


abbrev ES0 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat))
    (seed _x0 _x1 _x2 _x3 _x4 _x5 : Bytes) :=
  boundG cap e seed ia ib prior pend own m spent
abbrev ES1 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  opened e (32*(23*e+1)+1) (32*(23*e+1)+2) (ES0 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES2 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 8 x0 (21*e+1) (32*(23*e+2)+1) (ES1 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES3 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 8 x0 (21*e+2) (32*(23*e+3)+1) (ES2 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES4 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 8 x0 (21*e+3) (32*(23*e+4)+1) (ES3 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES5 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 9 x1 (21*e+4) (32*(23*e+5)+1) (ES4 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES6 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 9 x1 (21*e+5) (32*(23*e+6)+1) (ES5 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES7 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 9 x1 (21*e+6) (32*(23*e+7)+1) (ES6 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES8 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 10 x2 (21*e+7) (32*(23*e+8)+1) (ES7 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES9 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 10 x2 (21*e+8) (32*(23*e+9)+1) (ES8 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES10 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 10 x2 (21*e+9) (32*(23*e+10)+1) (ES9 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES11 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 11 x3 (21*e+10) (32*(23*e+11)+1) (ES10 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES12 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 11 x3 (21*e+11) (32*(23*e+12)+1) (ES11 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES13 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 11 x3 (21*e+12) (32*(23*e+13)+1) (ES12 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES14 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 12 x4 (21*e+13) (32*(23*e+14)+1) (ES13 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES15 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 12 x4 (21*e+14) (32*(23*e+15)+1) (ES14 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES16 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 12 x4 (21*e+15) (32*(23*e+16)+1) (ES15 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES17 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  started 13 x5 (21*e+16) (32*(23*e+17)+1) (ES16 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES18 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  received 13 x5 (21*e+17) (32*(23*e+18)+1) (ES17 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES19 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  finished 13 x5 (21*e+18) (32*(23*e+19)+1) (ES18 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES20 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  released e (21*e+19) (32*(23*e+20)+1) (ES19 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES21 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  offered e (21*e+20) (32*(23*e+21)+1) (32*(23*e+21)+2) (ES20 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES22 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  rotated e (21*e+21) (32*(23*e+22)+1) (32*(23*e+22)+2) (ES21 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ES23 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  closed (ES22 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)

/-- The last epoch after the release: the revocation and the two closes. -/
abbrev ESL21 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  revokedS (ES20 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ESL22 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  closed (ESL21 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)
abbrev ESL23 (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes) :=
  closed (ESL22 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5)

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
