import Fixture.GamePlan
set_option autoImplicit false

/-!
One epoch of the game on the fixed client: the blocks credited for the six honest sends and the
game's log of the epoch (`emit_epoch`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

abbrev tape6 {A : Type} (a0 a1 a2 a3 a4 a5 : A) : Tape A 6 :=
  .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))

def book6 (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T)
    (v0 v1 v2 v3 v4 v5 : Draw) : Ledger.Book 1024 16 :=
  [(tag (Post.wideHash key) m0 (raw v0),entryOf 8 (raw v0)),
   (tag (Post.wideHash key) m1 (raw v1),entryOf 9 (raw v1)),
   (tag (Post.wideHash key) m2 (raw v2),entryOf 10 (raw v2)),
   (tag (Post.wideHash key) m3 (raw v3),entryOf 11 (raw v3)),
   (tag (Post.wideHash key) m4 (raw v4),entryOf 12 (raw v4)),
   (tag (Post.wideHash key) m5 (raw v5),entryOf 13 (raw v5))]

/-- The block the game credits for an accepted honest set. -/
def blk (r : HashBridge.R) : Block := ofBytes 8320 (unbytes (Spec.cut (bytes 1088 r)).chunk)

abbrev sh6 (v0 v1 v2 v3 v4 v5 : Draw) : Post.SplitTape 6 :=
  tape6 (share v0) (share v1) (share v2) (share v3) (share v4) (share v5)
abbrev plan6 (v0 v1 v2 v3 v4 v5 : Draw) : Wide lab24 6 :=
  launch (label := lab24) rfl Fixture.schedule (sh6 v0 v1 v2 v3 v4 v5)

theorem logOf_done (book : Ledger.Book 1024 16) :
    logOf (shield (launch (label := lab24) rfl .done .nil)) book = [] := by
  rw [launch,shield,logOf]
theorem rekey_done (f : Nat → Ledger.Chunk 1024 16) (book : Ledger.Book 1024 16) :
    rekey (launch (label := lab24) rfl .done .nil) f book = book := by
  rw [launch,rekey]
theorem collect_done (book : Ledger.Book 1024 16) (bs : List Bool) :
    collect (launch (label := lab24) rfl .done .nil) book bs = [] := by
  rw [launch]; rfl


set_option maxHeartbeats 8000000 in
theorem plan_fix (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T) (v0 v1 v2 v3 v4 v5 : Draw) :
    let P := plan6 v0 v1 v2 v3 v4 v5
    let B := book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    let R := rekey P (fun _ => 0) B
    let slots := logOf (shield P) R
    let pay := Post.remotePay R (ballot (shield P) R)
    Transition.ready 11 slots pay = true ∧
      collect P B (Transition.takeMarks 11 slots pay) = [blk (raw v0),blk (raw v1),blk (raw v2),blk (raw v3)] := by
  intro P B R slots pay
  simp only [P,B,R,slots,pay,plan6,sh6,Fixture.schedule,book6,tape6,ballot,rekey_one,rekey_done,
]
  rw [logOf_one,logOf_one,logOf_one,logOf_one,logOf_one,logOf_one,logOf_done]
  simp [Post.stamp,Live.send,Post.outbound,Post.publicTag,Post.echoAt,Ledger.reply,revise,entryOf,
    Direct.put,Post.vote,Post.first,Post.remotePay,Post.credited,Transition.takeMarks,Transition.marked,
    Transition.ready,Post.tl]
  rw [collect_one,collect_one,collect_one,collect_one,collect_one,collect_one,collect_done]
  simp [blk]

/-- The game's log after one honest epoch: the frame of route 0 and the answer of each send. -/
def gameLog (x : Log) (key : Receiver.Bytes) (m0 m1 m2 m3 m4 m5 : T)
    (v0 v1 v2 v3 v4 v5 : Draw) : Log :=
  x ++ weave (Fixture.heads 8 (sh6 v0 v1 v2 v3 v4 v5))
      (observeReplies (book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5))

set_option maxHeartbeats 8000000 in
theorem emit_fix (dk key : Receiver.Bytes) (hk : key.length = 1104)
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
        none ∨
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
  · left; rfl
  · right
    have hrep : observeReplies (rekey P (fun _ => 0) B) = observeReplies B := safe_replies P B (fun _ => 0)
    simp only [Option.map_some,finishData,seen,hview,visible,build,Option.some.injEq,Prod.mk.injEq]
    have hout : ∀ q, sess.out (rekey P (fun _ => 0) B,Post.remotePay (rekey P (fun _ => 0) B)
        (ballot (shield P) (rekey P (fun _ => 0) B)),q) key = Y := by
      intro q
      show x ++ weave _ (observeReplies (rekey P (fun _ => 0) B)) = Y
      rw [hrep]; rfl
    refine ⟨rfl,?_⟩
    rw [hout]
    rfl

set_option maxHeartbeats 8000000 in
theorem emit_epoch (dk key : Receiver.Bytes) (hd : dk.length = 1040) (hk : key.length = 1104)
    (m0 m1 m2 m3 m4 m5 m6 m7 : T) (x : Log) (v0 v1 v2 v3 v4 v5 : Draw)
        (zs : Ledger.Coins 1024 16 6) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    let Y := gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    emit Fixture.system.cfg Fixture.system.p Fixture.system.f x (dk,key,pool)
        (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        none ∨
      emit Fixture.system.cfg Fixture.system.p Fixture.system.f x (dk,key,pool)
          (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        some (Y,if Fixture.number Y < 3 then
          .inr (heirKey (blk (raw v0)) (blk (raw v1)) (blk (raw v2)),
            Y ++ [document (Fixture.specimen.labels Y) dk (blk (raw v0)) (blk (raw v1)) (blk (raw v2))
              (blk (raw v3))])
          else .inl false) := by
  intro pool Y
  simp only [Y]
  obtain ⟨hr,hc⟩ := plan_fix key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
  rcases emit_fix dk key hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs with h | h
  · exact .inl h
  · right
    rw [h]
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
    by_cases rot : Fixture.number (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) < 3
    · rw [ite_eq_left rot]
      have ro : Fixture.specimen.rotate (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) = true := by
        show decide (Fixture.number _ < 3) = true; exact decide_eq_true rot
      simp only [enactByte,nextChoice,decideMode,ro,hr,hc,Bool.and_self,ite_true]
      exact clean_send (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5)
        (Fixture.specimen.labels (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5)) dk hd
        (blk (raw v0)) (blk (raw v1)) (blk (raw v2)) (blk (raw v3))
    · rw [ite_eq_right rot]
      have ro : Fixture.specimen.rotate (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) = false := by
        show decide (Fixture.number _ < 3) = false; exact decide_eq_false rot
      simp only [enactByte,nextChoice,ro,Bool.false_and,Bool.false_eq_true,ite_false]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
