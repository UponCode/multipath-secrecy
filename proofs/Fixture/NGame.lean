import Fixture.GameOk
import Fixture.NClient
set_option autoImplicit false

/-!
The game side of one epoch of the fixed client of `n` epochs: the lemmas of `GameEpoch` and
`GameOk` for `Fixture.systemN n`, where a rotation follows while fewer than `n - 1`
documents are published.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
open Host.HashBridge Counting
open WC (Tape tag)
open Retry.Receiver (maskOf ofBytes)

set_option maxHeartbeats 8000000 in
theorem emit_fixN (n : Nat) (dk key : Receiver.Bytes) (hk : key.length = 1104)
    (m0 m1 m2 m3 m4 m5 m6 m7 : T) (x : Log) (v0 v1 v2 v3 v4 v5 : Draw)
        (zs : Ledger.Coins 1024 16 6) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    let P := plan6 v0 v1 v2 v3 v4 v5
    let B := book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    let R := rekey P (fun _ => 0) B
    let slots := logOf (shield P) R
    let pay := Post.remotePay R (ballot (shield P) R)
    let Y := gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
        (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        none ∨
      emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
          (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        some (Y,enactByte (nextChoice (Fixture.specimenN n) Y) slots pay dk
          (collect P B (decideMode (nextChoice (Fixture.specimenN n) Y) slots pay).2)) := by
  intro pool P B R slots pay Y
  have run := run_six dk key hk m0 m1 m2 m3 m4 m5 m6 m7 v0 v1 v2 v3 v4 v5
  have hemit : emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
      (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      (prepare (Fixture.specimenN n) x (dk,key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).map
        (finishData (Fixture.specimenN n) x (dk,key,pool)) := prepare_eq _ _ _ _
  rw [hemit]
  simp only [prepare]
  have hdec : decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      ((sh6 v0 v1 v2 v3 v4 v5,_),tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5),.nil,
          zs) := rfl
  let sess : Session Log 6 := ⟨lab24,rfl,plan6 v0 v1 v2 v3 v4 v5,fun _ _ _ => none,
    fun v _ => x ++ weave (Fixture.heads 8 (sh6 v0 v1 v2 v3 v4 v5)) (observeReplies v.1)⟩
  have hsel : (policyOf (Fixture.specimenN n)).select x
      (decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).1 = sess := by
    rw [hdec]; rfl
  have hraw : (decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).2.1 =
      tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5) := by rw [hdec]
  have hview : (byteView (Fixture.specimenN n).cfg sess (dk,key,pool)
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
theorem emit_someN (n : Nat) (dk key : Receiver.Bytes) (hk : key.length = 1104)
    (m0 m1 m2 m3 m4 m5 m6 m7 : T) (x : Log) (v0 v1 v2 v3 v4 v5 : Draw)
        (zs : Ledger.Coins 1024 16 6) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    let P := plan6 v0 v1 v2 v3 v4 v5
    let B := book6 key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    let R := rekey P (fun _ => 0) B
    let slots := logOf (shield P) R
    let pay := Post.remotePay R (ballot (shield P) R)
    let Y := gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
        (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        some (Y,enactByte (nextChoice (Fixture.specimenN n) Y) slots pay dk
          (collect P B (decideMode (nextChoice (Fixture.specimenN n) Y) slots pay).2)) := by
  intro pool P B R slots pay Y
  have run := run_six dk key hk m0 m1 m2 m3 m4 m5 m6 m7 v0 v1 v2 v3 v4 v5
  have hemit : emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
      (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      (prepare (Fixture.specimenN n) x (dk,key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).map
        (finishData (Fixture.specimenN n) x (dk,key,pool)) := prepare_eq _ _ _ _
  rw [hemit]
  simp only [prepare]
  have hdec : decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
      ((sh6 v0 v1 v2 v3 v4 v5,_),tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5),.nil,
          zs) := rfl
  let sess : Session Log 6 := ⟨lab24,rfl,plan6 v0 v1 v2 v3 v4 v5,fun _ _ _ => none,
    fun v _ => x ++ weave (Fixture.heads 8 (sh6 v0 v1 v2 v3 v4 v5)) (observeReplies v.1)⟩
  have hsel : (policyOf (Fixture.specimenN n)).select x
      (decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).1 = sess := by
    rw [hdec]; rfl
  have hraw : (decodeInput (policyOf (Fixture.specimenN n)) x (key,pool) (tape6 v0 v1 v2 v3 v4 v5,.nil,zs)).2.1 =
      tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5) := by rw [hdec]
  have hview : (byteView (Fixture.specimenN n).cfg sess (dk,key,pool)
      (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).1 = B := run
  rw [hsel,hraw,hdec,hview]
  split
  · rename_i h
    exfalso
    have hb := honest_fix key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    have hpay : (byteView (Fixture.specimenN n).cfg sess (dk,key,pool)
        (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).2.1 =
        Post.localPay (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5)) B (ballot (shield P) B) := by
      show Post.localPay _ (byteView (Fixture.specimenN n).cfg sess (dk,key,pool)
        (tape6 (raw v0) (raw v1) (raw v2) (raw v3) (raw v4) (raw v5))).1
        (ballot (shield sess.plan) (byteView (Fixture.specimenN n).cfg sess (dk,key,pool)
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

set_option maxHeartbeats 8000000 in
theorem emit_epochN (n : Nat) (dk key : Receiver.Bytes) (hd : dk.length = 1040) (hk : key.length = 1104)
    (m0 m1 m2 m3 m4 m5 m6 m7 : T) (x : Log) (v0 v1 v2 v3 v4 v5 : Draw)
        (zs : Ledger.Coins 1024 16 6) :
    let pool : MS := [(8,m0),(9,m1),(10,m2),(11,m3),(12,m4),(13,m5),(14,m6),(15,m7)]
    let Y := gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
    emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
        (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        none ∨
      emit (Fixture.systemN n).cfg (Fixture.systemN n).p (Fixture.systemN n).f x (dk,key,pool)
          (tape6 v0 v1 v2 v3 v4 v5,.nil,zs) =
        some (Y,if Fixture.number Y < n - 1 then
          .inr (heirKey (blk (raw v0)) (blk (raw v1)) (blk (raw v2)),
            Y ++ [document ((Fixture.specimenN n).labels Y) dk (blk (raw v0)) (blk (raw v1)) (blk (raw v2))
              (blk (raw v3))])
          else .inl false) := by
  intro pool Y
  simp only [Y]
  obtain ⟨hr,hc⟩ := plan_fix key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5
  rcases emit_fixN n dk key hk m0 m1 m2 m3 m4 m5 m6 m7 x v0 v1 v2 v3 v4 v5 zs with h | h
  · exact .inl h
  · right
    rw [h]
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
    by_cases rot : Fixture.number (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) < n - 1
    · rw [ite_eq_left rot]
      have ro : (Fixture.specimenN n).rotate (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) = true := by
        show decide (Fixture.number _ < n - 1) = true; exact decide_eq_true rot
      simp only [enactByte,nextChoice,decideMode,ro,hr,hc,Bool.and_self,ite_true]
      exact clean_send (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5)
        ((Fixture.specimenN n).labels (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5)) dk hd
        (blk (raw v0)) (blk (raw v1)) (blk (raw v2)) (blk (raw v3))
    · rw [ite_eq_right rot]
      have ro : (Fixture.specimenN n).rotate (gameLog x key m0 m1 m2 m3 m4 m5 v0 v1 v2 v3 v4 v5) = false := by
        show decide (Fixture.number _ < n - 1) = false; exact decide_eq_false rot
      simp only [enactByte,nextChoice,ro,Bool.false_and,Bool.false_eq_true,ite_false]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Dispatch
