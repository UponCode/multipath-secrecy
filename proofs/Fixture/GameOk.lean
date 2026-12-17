import Fixture.GameEpoch
set_option autoImplicit false

/-!
The game never refuses the round of the fixed client: every slot is sent and the local payment
list equals the one reconstructed from the book (`honest_fix`), so `emit` returns a value
(`emit_some`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

theorem slot_ack (j : Nat) (r : HashBridge.R) :
    Ledger.Demo.forward 16 (some (unbytes (word j ++ (Spec.cut (bytes 1088 r)).ack))) =
      some (Returns.token r) := by
  rw [HashBridge.cut_bytes]
  simp only [Ledger.Demo.forward,Option.map_some,unbytes,List.map_append]
  have h4 : (List.map UInt8.toBitVec (word j)).length = 4 := by simp [word]
  rw [List.drop_left' h4]
  have e : List.map UInt8.toBitVec (bytes 16 (Retry.Pilot.derive (d := 8192) (v := 128) (c := 128) (w := 128) r).ack) =
      Retry.Receiver.toBytes 16 (Retry.Pilot.derive (d := 8192) (v := 128) (c := 128) (w := 128) r).ack := inv _
  rw [e,Retry.Receiver.ofBytes_toBytes 16 _ rfl]
  rfl

theorem slot_chunk (r : HashBridge.R) :
    (RootPair.legitimate 0 r).fst.chunk = ofBytes 8320 (unbytes (Spec.cut (bytes 1088 r)).chunk) := by
  rw [HashBridge.cut_bytes]
  have e : unbytes (bytes 1040 (Retry.Pilot.derive (d := 8192) (v := 128) (c := 128) (w := 128) r).chunk) =
      Retry.Receiver.toBytes 1040 (Retry.Pilot.derive (d := 8192) (v := 128) (c := 128) (w := 128) r).chunk := inv _
  simp only [e]
  rw [Retry.Receiver.ofBytes_toBytes 1040 _ rfl]
  rfl

set_option maxHeartbeats 8000000 in
/-- On the honest book of the fixed epoch every slot was sent, and Alice's own payment list
equals the one reconstructed from the book. -/
theorem honest_fix (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T) (v0 v1 v2 v3 v4 v5 : Draw) :
    let P := plan6 v0 v1 v2 v3 v4 v5
    let B := book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    honestSlots (shield P) B = true ∧
      Post.localPay (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5)) B (ballot (shield P) B) =
        Post.remotePay B (ballot (shield P) B) := by
  intro P B
  simp only [P,B,plan6,sh6,Fixture.schedule,book6,tape6,ballot,honestSlots]
  rw [logOf_one,logOf_one,logOf_one,logOf_one,logOf_one,logOf_one,logOf_done]
  simp [Post.stamp,Live.send,Post.outbound,Post.publicTag,Post.echoAt,Ledger.reply,entryOf,
    Post.vote,Post.first,Post.remotePay,Post.credited,Post.localPay,Post.tl,slot_ack,slot_chunk]

set_option maxHeartbeats 8000000 in
theorem emit_some (dk key : Receiver.Bytes) (hk : key.length = 1104)
    (m0 m1 m2 m3 m4 m5 m6 m7 : T) (x : Log) (v0 v1 v2 v3 v4 v5 : Draw)
        (zs : Ledger.Coins 1024 16 6) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    let P := plan6 v0 v1 v2 v3 v4 v5
    let B := book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    let R := rekey P (fun _ => 0) B
    let slots := logOf (shield P) R
    let pay := Post.remotePay R (ballot (shield P) R)
    let Y := gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    emit Fixture.system.cfg Fixture.system.p Fixture.system.f x (dk,key,pool)
        (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        some (Y,enactByte (nextChoice Fixture.specimen Y) slots pay dk
          (collect P B (decideMode (nextChoice Fixture.specimen Y) slots pay).2)) := by
  intro pool P B R slots pay Y
  have run := run_six dk key hk m0 m1 m2 m3 m4 m5 m6 m7 v0 v1 v2 v3 v4 v5
  have hemit : emit Fixture.system.cfg Fixture.system.p Fixture.system.f x (dk,key,pool)
      (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      (prepare Fixture.specimen x (dk,key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).map
        (finishData Fixture.specimen x (dk,key,pool)) := prepare_eq _ _ _ _
  rw [hemit]
  simp only [prepare]
  have hdec : decodeInput (policyOf Fixture.specimen) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      ((sh6 v0 v1 v2 v3 v4 v5,_),tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5),.nil,
          zs) := rfl
  let sess : Session Log 6 := ⟨lab24,rfl,plan6 v0 v1 v2 v3 v4 v5,fun _ _ _ => none,
    fun v _ => x ++ weave (Fixture.heads 8 (sh6 v0 v1 v2 v3 v4 v5)) (observeReplies v.1)⟩
  have hsel : (policyOf Fixture.specimen).select x
      (decodeInput (policyOf Fixture.specimen) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).1 = sess := by
    rw [hdec]; rfl
  have hraw : (decodeInput (policyOf Fixture.specimen) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).2.1 =
      tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5) := by rw [hdec]
  have hview : (byteView Fixture.specimen.cfg sess (dk,key,pool)
      (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).1 = B := run
  rw [hsel,hraw,hdec,hview]
  split
  · rename_i h
    exfalso
    have hb := honest_fix key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    have hpay : (byteView Fixture.specimen.cfg sess (dk,key,pool)
        (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).2.1 =
        Post.localPay (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5)) B (ballot (shield P) B) := by
      show Post.localPay _ (byteView Fixture.specimen.cfg sess (dk,key,pool)
        (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).1
        (ballot (shield sess.plan) (byteView Fixture.specimen.cfg sess (dk,key,pool)
        (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).1) = _
      rw [hview]
    have hP : sess.plan = P := rfl
    obtain ⟨hb1,hb2⟩ := hb
    simp only [broken,hview,hpay,hP] at h
    simp [hit] at h
    simp only [P,B] at h
    rcases h with h | h
    · rw [hb1] at h; exact Bool.noConfusion h
    · exact h hb2
  · have hrep : observeReplies (rekey P (fun _ => 0) B) = observeReplies B := safe_replies P B (fun _ => 0)
    simp only [Option.map_some,finishData,seen,hview,visible,build,Option.some.injEq,Prod.mk.injEq]
    have hout : ∀ q, sess.out (rekey P (fun _ => 0) B,Post.remotePay (rekey P (fun _ => 0) B)
        (ballot (shield P) (rekey P (fun _ => 0) B)),q) key = Y := by
      intro q
      show x ++ weave _ (observeReplies (rekey P (fun _ => 0) B)) = Y
      rw [hrep]; rfl
    refine ⟨rfl,?_⟩
    rw [hout]
    rfl


end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
