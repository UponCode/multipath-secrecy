import Fixture.NClient
set_option autoImplicit false

/-!
Provisioning with session cap `cap` (`boot_okN`) and the boundary between a rotating epoch
and the next one (`bndG`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

syntax "host_fsym" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules

  | `(tactic| host_fsym [$args,*]) => `(tactic| simp (config := {maxSteps := 50000000, arith := true}) [$args,*, parentLimit, idLimit, List.min?, Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.compile_correct,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.run,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.Term.read,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.receiveDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.answerDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.fenceDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.progressDecisionTree,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.batchDecision,Retry.Renewal.Onward.Lifetime.Transition.Stream.Dispatch.publishDecision, Transfer.word_number, put_ne, put_swap, put_same, put_put, World.lost, raise, access, look, find, durable, memory, coin, token, choice, Part.restore, transaction, cleanup, attempt, each, Loose.bad, Loose.is, mayRefuse, connection, mapEach, need, Loose.need, xorB, rule, attr, setAttr, self?, setSelf, dictSet, dictGet, dictPop, Sql.row, Sql.exec, Sql.dev, Sql.ask, Sql.setDev, Sql.guarded, Sql.value, Sql.without, Sql.names, Sql.ordered, Sql.insertRow, Sql.generation, Sql.mark, Sql.setMark, Sql.setGeneration, Sql.changed, Sql.mask, Sql.dropMask, Sql.chunk, Sql.dropChunk, Sql.addMasks, Sql.addChunk, Sql.addRecovery, Sql.dropRecovery, Sql.recovery, Sql.firstMask, Sql.application, Sql.whole, Sql.addRecord, Sql.setIntent, Sql.intent, Sql.heldSecret, readMark, replace, publishMark, peek, moveStaged, dropStaged, freshDevice, New.blank, New.create, New.part, New.tables, New.insert, New.anchor, New.remove, Policy.read, Policy.edit, Policy.guarded, Site.read, Site.edit, Site.spend, Endpoint.roundTag, Endpoint.verify, Sql.addRecoveryPair, keyIds, Sql.missing, twoFrames, goodName, nameOf, blockNames, samePosition, nextLabel, serialOf, closeHandle, clearControl, Policy.create, Site.addRange, wireId, parseFrame, children, fromRaw, Endpoint.reload, Endpoint.anchored, Endpoint.writeAnchor, Endpoint.step, Endpoint.kept, Endpoint.live, Endpoint.takeMask, Endpoint.takeChunk, Endpoint.grant, Endpoint.spendStart, Endpoint.released, Endpoint.nextParent, Endpoint.start, Endpoint.streamReceive, Endpoint.receiveRound, Endpoint.streamAnswer, Endpoint.confirm, Core.side, Core.transition, Core.rotationAllowed, Core.stream, Core.status, Core.active, Core.settled, Core.fence, Core.settle, localBatch, Core.issueLocal, Core.fetchLocal, Core.prepareRotation, Core.resume, Core.start, Core.receive, Core.finish, witness, identities, marksOf, Controller.close, Controller.floor, Controller.history, Controller.stage, Controller.commit, Controller.publish, Controller.guard, Controller.revoke, Controller.fail, Controller.authorize, Controller.start, Controller.receive, Controller.finish, Controller.settle, Controller.recoverPrefix, Controller.select, Controller.matches, Controller.agree, Controller.release, reserve, provision, create, Endpoint.remember, Endpoint.sweep, Endpoint.sessionLimits, Endpoint.open, Core.open, withCore, Controller.open, provisionPair, Endpoint.paths, Endpoint.newStore, Endpoint.finish, Endpoint.successor, Endpoint.samePlace, Endpoint.handOver, Endpoint.takeOver, Endpoint.openWithReceipt, Core.offerRotation, Core.takeRotation, Core.activate, Controller.offer, Controller.rotate, World.empty, range8, Stream.Dispatch.evaluate, Dispatch.lower, Option.filter, Commit.insertAll, range32, Execution.Boot.process, Dispatch.withSeed, Dispatch.Fixture.boot, Dispatch.Fixture.env, provisioned, Process.next, Command.run, List.map])

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
/-- The process after provisioning a pair with session cap `cap` is described by the epoch-0
boundary, and every place from index 2 on is empty. -/
theorem boot_okN (cap : Nat) (seed : Bytes) (len : seed.length = 2272) (h1 : 1 ≤ cap)
    (h2 : cap < 2^63) (i : Nat) (hi : 2 ≤ i) :
    let p := Execution.Boot.process (Dispatch.withSeed (Dispatch.Fixture.bootN cap) seed)
    Desc 0 (boundG cap 0 seed 2 3 1 4 0 1 []) p ∧ EmptyAt i p := by
  intro p
  have n0 : i ≠ 0 := by omega
  have n1 : i ≠ 1 := by omega
  have c0 : cap ≠ 0 := by omega
  have c2 : ¬ (18446744073709551593 ≤ cap) := by omega
  simp only [Desc,EmptyAt,boundG]
  host_fsym [p,len,n0,n1,c0,c2,ndN,Dispatch.Fixture.bootN,nd,Dispatch.Fixture.newDev,freshDevice]

set_option maxHeartbeats 16000000 in
/-- After a rotating epoch and the close, the process is described by the start of the next
epoch, whose seed is the secret of blocks 8, 9 and 10. -/
theorem bndG (cap e ia ib prior pend own m : Nat) (spent : List (Nat × Nat))
    (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hcap : e + 1 < cap)
    (h : Desc e (ES23 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) :
    Desc (e+1) (boundG cap (e+1) (C6.secret (Spec.pads (Spec.cut (slice x0 0 1088)).chunk
        (Spec.cut (slice x1 0 1088)).chunk (Spec.cut (slice x2 0 1088)).chunk))
      (32*(23*e+21)+1) (32*(23*e+22)+1) (32*(23*e+21)+2) (32*(23*e+22)+2) (32*(23*e+1)+1) 2
      ((e,12)::(e,13)::spent)) p := by
  have b1 : e ≤ 18446744073709551590 := by omega
  have c1 : ¬ (cap ≤ e + 1) := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,ES16,ES17,ES18,ES19,ES20,ES21,ES22,ES23,boundG,opened,
      started,received,finished,released,offered,rotated,closed,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f2 ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  host_sym [b1,c1,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',
      hha',hhb',aa,ab,ac,ad,ae,af,ag,ah,ai,aj,nd,Dispatch.Fixture.newDev,freshDevice,Spec.heir,
      Spec.closing,Spec.pads,Spec.receipt,Spec.ticket,Spec.take,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,secret_six,receiptKey_six,receiptMasks_six,tick,range8]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
