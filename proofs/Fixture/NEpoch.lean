import Fixture.NStep0
import Fixture.NStep1
import Fixture.NStep2
import Fixture.NStep3
import Fixture.NStep4
import Fixture.NStep5
import Fixture.NLast
import Fixture.NChain
set_option autoImplicit false

/-!
A rotating epoch (`e + 1 < n`): the 23 step lemmas composed into one run of the
dispatcher over the slots of the epoch (`epochR`).
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 32000000 in
theorem epochR (n e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat))
    (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (pre : List (Option Shown)) (hl0 : pre.length = 23*e)
    (he : 21 * e + 23 < 2^63) (hcap : e + 1 < n) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (hpend : pend < 32*(23*e+1)) (hsp : ∀ q ∈ spent, q.1 < e)
    (h : Desc e (ES0 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    ∃ p', Dispatch.advance (Dispatch.Fixture.fixedN n) ⟨p,pre,false⟩
        (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) =
      ⟨p',pre ++ [none,
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2]),
        some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))),
        some (.verdict true),
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2]),
        some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))),
        some (.verdict true),
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2]),
        some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))),
        some (.verdict true),
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]),
        some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))),
        some (.verdict true),
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2]),
        some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))),
        some (.verdict true),
        some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2]),
        some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))),
        some (.verdict true),
        some (.batch (batchAt e x4 x5)),
        some (.document (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk)),
        some (.epoch (e+1)),
        none],false⟩ ∧
      Desc e (ES23 n e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p' ∧ EmptyAt (e+2) p' ∧ EmptyAt i p' := by
  have dist : Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] [] =
      [[],[x0],[],[],[x1],[],[],[x2],[],[],[x3],[],[],[x4],[],[],[x5],[],[],[],[],[],[]] := rfl
  rw [dist]
  have hlt : e < n := by omega
  have nle : ¬ (n ≤ e) := by omega
  have ne1 : ¬ (e = n - 1) := by omega
  have lt1 : e < n - 1 := by omega
  -- command 0
  obtain ⟨⟨o0,d0⟩,a0,b0⟩ := gs0 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p he hia hib hi hpend h f2 fi
  rw [chainStep hl0 (by
      have hd : (23*e)/23 = e := by omega
      have hm : (23*e)%23 = 0 := by omega
      simp only [Dispatch.Fixture.commandN,hl0,hd,hm]
      simp [nle]) o0]
  generalize (Process.next C6 p (.construct (.val 1)) (envAt (23*e+1) [])).1 = p1 at d0 a0 b0 ⊢
  generalize hS1 : pre ++ [none] = S1
  have hl1 : S1.length = 23*e+1 := by
    rw [← hS1,List.length_append,hl0]; rfl
  have hg1 : S1.getLast? = some (none) := by rw [← hS1]; simp
  -- command 1
  obtain ⟨⟨o1,d1⟩,a1,b1⟩ := gs1 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p1 he hia hib hi d0 a0 b0
  rw [chainStep hl1 (by
      have hd : (23*e+1)/23 = e := by omega
      have hm : (23*e+1)%23 = 1 := by omega
      simp only [Dispatch.Fixture.commandN,hl1,hd,hm,hg1]
      simp [nle,req]) o1]
  generalize (Process.next C6 p1 (.start (req e 1)) (envAt (23*e+1+1) [x0])).1 = p2 at d1 a1 b1 ⊢
  generalize hS2 : S1 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])] = S2
  have hl2 : S2.length = 23*e+2 := by
    rw [← hS2,List.length_append,hl1]; rfl
  have hg2 : S2.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) := by rw [← hS2]; simp
  -- command 2
  obtain ⟨⟨o2,d2⟩,a2,b2⟩ := gs2 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p2 he hia hib hi d1 a1 b1
  rw [chainStep hl2 (by
      have hd : (23*e+2)/23 = e := by omega
      have hm : (23*e+2)%23 = 2 := by omega
      simp only [Dispatch.Fixture.commandN,hl2,hd,hm,hg2]
      simp [nle,req]) o2]
  generalize (Process.next C6 p2 (.receive (req e 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt (23*e+2+1) [])).1 = p3 at d2 a2 b2 ⊢
  generalize hS3 : S2 ++ [some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))] = S3
  have hl3 : S3.length = 23*e+3 := by
    rw [← hS3,List.length_append,hl2]; rfl
  have hg3 : S3.getLast? = some (some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack)))) := by rw [← hS3]; simp
  -- command 3
  obtain ⟨⟨o3,d3⟩,a3,b3⟩ := gs3 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p3 he hia hib hi d2 a2 b2
  rw [chainStep hl3 (by
      have hd : (23*e+3)/23 = e := by omega
      have hm : (23*e+3)%23 = 3 := by omega
      simp only [Dispatch.Fixture.commandN,hl3,hd,hm,hg3]
      simp [nle,req]) o3]
  generalize (Process.next C6 p3 (.finish (req e 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt (23*e+3+1) [])).1 = p4 at d3 a3 b3 ⊢
  generalize hS4 : S3 ++ [some (.verdict true)] = S4
  have hl4 : S4.length = 23*e+4 := by
    rw [← hS4,List.length_append,hl3]; rfl
  have hg4 : S4.getLast? = some (some (.verdict true)) := by rw [← hS4]; simp
  -- command 4
  obtain ⟨⟨o4,d4⟩,a4,b4⟩ := gs4 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p4 he hia hib hi d3 a3 b3
  rw [chainStep hl4 (by
      have hd : (23*e+4)/23 = e := by omega
      have hm : (23*e+4)%23 = 4 := by omega
      simp only [Dispatch.Fixture.commandN,hl4,hd,hm,hg4]
      simp [nle,req]) o4]
  generalize (Process.next C6 p4 (.start (req e 4)) (envAt (23*e+4+1) [x1])).1 = p5 at d4 a4 b4 ⊢
  generalize hS5 : S4 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])] = S5
  have hl5 : S5.length = 23*e+5 := by
    rw [← hS5,List.length_append,hl4]; rfl
  have hg5 : S5.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) := by rw [← hS5]; simp
  -- command 5
  obtain ⟨⟨o5,d5⟩,a5,b5⟩ := gs5 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p5 he hia hib hi d4 a4 b4
  rw [chainStep hl5 (by
      have hd : (23*e+5)/23 = e := by omega
      have hm : (23*e+5)%23 = 5 := by omega
      simp only [Dispatch.Fixture.commandN,hl5,hd,hm,hg5]
      simp [nle,req]) o5]
  generalize (Process.next C6 p5 (.receive (req e 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt (23*e+5+1) [])).1 = p6 at d5 a5 b5 ⊢
  generalize hS6 : S5 ++ [some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))] = S6
  have hl6 : S6.length = 23*e+6 := by
    rw [← hS6,List.length_append,hl5]; rfl
  have hg6 : S6.getLast? = some (some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack)))) := by rw [← hS6]; simp
  -- command 6
  obtain ⟨⟨o6,d6⟩,a6,b6⟩ := gs6 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p6 he hia hib hi d5 a5 b5
  rw [chainStep hl6 (by
      have hd : (23*e+6)/23 = e := by omega
      have hm : (23*e+6)%23 = 6 := by omega
      simp only [Dispatch.Fixture.commandN,hl6,hd,hm,hg6]
      simp [nle,req]) o6]
  generalize (Process.next C6 p6 (.finish (req e 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt (23*e+6+1) [])).1 = p7 at d6 a6 b6 ⊢
  generalize hS7 : S6 ++ [some (.verdict true)] = S7
  have hl7 : S7.length = 23*e+7 := by
    rw [← hS7,List.length_append,hl6]; rfl
  have hg7 : S7.getLast? = some (some (.verdict true)) := by rw [← hS7]; simp
  -- command 7
  obtain ⟨⟨o7,d7⟩,a7,b7⟩ := gs7 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p7 he hia hib hi d6 a6 b6
  rw [chainStep hl7 (by
      have hd : (23*e+7)/23 = e := by omega
      have hm : (23*e+7)%23 = 7 := by omega
      simp only [Dispatch.Fixture.commandN,hl7,hd,hm,hg7]
      simp [nle,req]) o7]
  generalize (Process.next C6 p7 (.start (req e 7)) (envAt (23*e+7+1) [x2])).1 = p8 at d7 a7 b7 ⊢
  generalize hS8 : S7 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])] = S8
  have hl8 : S8.length = 23*e+8 := by
    rw [← hS8,List.length_append,hl7]; rfl
  have hg8 : S8.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) := by rw [← hS8]; simp
  -- command 8
  obtain ⟨⟨o8,d8⟩,a8,b8⟩ := gs8 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p8 he hia hib hi d7 a7 b7
  rw [chainStep hl8 (by
      have hd : (23*e+8)/23 = e := by omega
      have hm : (23*e+8)%23 = 8 := by omega
      simp only [Dispatch.Fixture.commandN,hl8,hd,hm,hg8]
      simp [nle,req]) o8]
  generalize (Process.next C6 p8 (.receive (req e 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt (23*e+8+1) [])).1 = p9 at d8 a8 b8 ⊢
  generalize hS9 : S8 ++ [some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))] = S9
  have hl9 : S9.length = 23*e+9 := by
    rw [← hS9,List.length_append,hl8]; rfl
  have hg9 : S9.getLast? = some (some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack)))) := by rw [← hS9]; simp
  -- command 9
  obtain ⟨⟨o9,d9⟩,a9,b9⟩ := gs9 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p9 he hia hib hi d8 a8 b8
  rw [chainStep hl9 (by
      have hd : (23*e+9)/23 = e := by omega
      have hm : (23*e+9)%23 = 9 := by omega
      simp only [Dispatch.Fixture.commandN,hl9,hd,hm,hg9]
      simp [nle,req]) o9]
  generalize (Process.next C6 p9 (.finish (req e 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt (23*e+9+1) [])).1 = p10 at d9 a9 b9 ⊢
  generalize hS10 : S9 ++ [some (.verdict true)] = S10
  have hl10 : S10.length = 23*e+10 := by
    rw [← hS10,List.length_append,hl9]; rfl
  have hg10 : S10.getLast? = some (some (.verdict true)) := by rw [← hS10]; simp
  -- command 10
  obtain ⟨⟨o10,d10⟩,a10,b10⟩ := gs10 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p10 he hia hib hi d9 a9 b9
  rw [chainStep hl10 (by
      have hd : (23*e+10)/23 = e := by omega
      have hm : (23*e+10)%23 = 10 := by omega
      simp only [Dispatch.Fixture.commandN,hl10,hd,hm,hg10]
      simp [nle,req]) o10]
  generalize (Process.next C6 p10 (.start (req e 10)) (envAt (23*e+10+1) [x3])).1 = p11 at d10 a10 b10 ⊢
  generalize hS11 : S10 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])] = S11
  have hl11 : S11.length = 23*e+11 := by
    rw [← hS11,List.length_append,hl10]; rfl
  have hg11 : S11.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) := by rw [← hS11]; simp
  -- command 11
  obtain ⟨⟨o11,d11⟩,a11,b11⟩ := gs11 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p11 he hia hib hi d10 a10 b10
  rw [chainStep hl11 (by
      have hd : (23*e+11)/23 = e := by omega
      have hm : (23*e+11)%23 = 11 := by omega
      simp only [Dispatch.Fixture.commandN,hl11,hd,hm,hg11]
      simp [nle,req]) o11]
  generalize (Process.next C6 p11 (.receive (req e 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt (23*e+11+1) [])).1 = p12 at d11 a11 b11 ⊢
  generalize hS12 : S11 ++ [some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))] = S12
  have hl12 : S12.length = 23*e+12 := by
    rw [← hS12,List.length_append,hl11]; rfl
  have hg12 : S12.getLast? = some (some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack)))) := by rw [← hS12]; simp
  -- command 12
  obtain ⟨⟨o12,d12⟩,a12,b12⟩ := gs12 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p12 he hia hib hi d11 a11 b11
  rw [chainStep hl12 (by
      have hd : (23*e+12)/23 = e := by omega
      have hm : (23*e+12)%23 = 12 := by omega
      simp only [Dispatch.Fixture.commandN,hl12,hd,hm,hg12]
      simp [nle,req]) o12]
  generalize (Process.next C6 p12 (.finish (req e 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt (23*e+12+1) [])).1 = p13 at d12 a12 b12 ⊢
  generalize hS13 : S12 ++ [some (.verdict true)] = S13
  have hl13 : S13.length = 23*e+13 := by
    rw [← hS13,List.length_append,hl12]; rfl
  have hg13 : S13.getLast? = some (some (.verdict true)) := by rw [← hS13]; simp
  -- command 13
  obtain ⟨⟨o13,d13⟩,a13,b13⟩ := gs13 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p13 he hia hib hi d12 a12 b12
  rw [chainStep hl13 (by
      have hd : (23*e+13)/23 = e := by omega
      have hm : (23*e+13)%23 = 13 := by omega
      simp only [Dispatch.Fixture.commandN,hl13,hd,hm,hg13]
      simp [nle,req]) o13]
  generalize (Process.next C6 p13 (.start (req e 13)) (envAt (23*e+13+1) [x4])).1 = p14 at d13 a13 b13 ⊢
  generalize hS14 : S13 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])] = S14
  have hl14 : S14.length = 23*e+14 := by
    rw [← hS14,List.length_append,hl13]; rfl
  have hg14 : S14.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) := by rw [← hS14]; simp
  -- command 14
  obtain ⟨⟨o14,d14⟩,a14,b14⟩ := gs14 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p14 he hia hib hi d13 a13 b13
  rw [chainStep hl14 (by
      have hd : (23*e+14)/23 = e := by omega
      have hm : (23*e+14)%23 = 14 := by omega
      simp only [Dispatch.Fixture.commandN,hl14,hd,hm,hg14]
      simp [nle,req]) o14]
  generalize (Process.next C6 p14 (.receive (req e 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt (23*e+14+1) [])).1 = p15 at d14 a14 b14 ⊢
  generalize hS15 : S14 ++ [some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))] = S15
  have hl15 : S15.length = 23*e+15 := by
    rw [← hS15,List.length_append,hl14]; rfl
  have hg15 : S15.getLast? = some (some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack)))) := by rw [← hS15]; simp
  -- command 15
  obtain ⟨⟨o15,d15⟩,a15,b15⟩ := gs15 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p15 he hia hib hi d14 a14 b14
  rw [chainStep hl15 (by
      have hd : (23*e+15)/23 = e := by omega
      have hm : (23*e+15)%23 = 15 := by omega
      simp only [Dispatch.Fixture.commandN,hl15,hd,hm,hg15]
      simp [nle,req]) o15]
  generalize (Process.next C6 p15 (.finish (req e 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt (23*e+15+1) [])).1 = p16 at d15 a15 b15 ⊢
  generalize hS16 : S15 ++ [some (.verdict true)] = S16
  have hl16 : S16.length = 23*e+16 := by
    rw [← hS16,List.length_append,hl15]; rfl
  have hg16 : S16.getLast? = some (some (.verdict true)) := by rw [← hS16]; simp
  -- command 16
  obtain ⟨⟨o16,d16⟩,a16,b16⟩ := gs16 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p16 he hia hib hi d15 a15 b15
  rw [chainStep hl16 (by
      have hd : (23*e+16)/23 = e := by omega
      have hm : (23*e+16)%23 = 16 := by omega
      simp only [Dispatch.Fixture.commandN,hl16,hd,hm,hg16]
      simp [nle,req]) o16]
  generalize (Process.next C6 p16 (.start (req e 16)) (envAt (23*e+16+1) [x5])).1 = p17 at d16 a16 b16 ⊢
  generalize hS17 : S16 ++ [some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])] = S17
  have hl17 : S17.length = 23*e+17 := by
    rw [← hS17,List.length_append,hl16]; rfl
  have hg17 : S17.getLast? = some (some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) := by rw [← hS17]; simp
  -- command 17
  obtain ⟨⟨o17,d17⟩,a17,b17⟩ := gs17 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p17 he hia hib hi d16 a16 b16
  rw [chainStep hl17 (by
      have hd : (23*e+17)/23 = e := by omega
      have hm : (23*e+17)%23 = 17 := by omega
      simp only [Dispatch.Fixture.commandN,hl17,hd,hm,hg17]
      simp [nle,req]) o17]
  generalize (Process.next C6 p17 (.receive (req e 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt (23*e+17+1) [])).1 = p18 at d17 a17 b17 ⊢
  generalize hS18 : S17 ++ [some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))] = S18
  have hl18 : S18.length = 23*e+18 := by
    rw [← hS18,List.length_append,hl17]; rfl
  have hg18 : S18.getLast? = some (some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack)))) := by rw [← hS18]; simp
  -- command 18
  obtain ⟨⟨o18,d18⟩,a18,b18⟩ := gs18 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p18 he hia hib hi d17 a17 b17
  rw [chainStep hl18 (by
      have hd : (23*e+18)/23 = e := by omega
      have hm : (23*e+18)%23 = 18 := by omega
      simp only [Dispatch.Fixture.commandN,hl18,hd,hm,hg18]
      simp [nle,req]) o18]
  generalize (Process.next C6 p18 (.finish (req e 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt (23*e+18+1) [])).1 = p19 at d18 a18 b18 ⊢
  generalize hS19 : S18 ++ [some (.verdict true)] = S19
  have hl19 : S19.length = 23*e+19 := by
    rw [← hS19,List.length_append,hl18]; rfl
  have hg19 : S19.getLast? = some (some (.verdict true)) := by rw [← hS19]; simp
  -- command 19
  obtain ⟨⟨o19,d19⟩,a19,b19⟩ := gs19 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p19 he hia hib hi hlt hsp d18 a18 b18
  rw [chainStep hl19 (by
      have hd : (23*e+19)/23 = e := by omega
      have hm : (23*e+19)%23 = 19 := by omega
      simp only [Dispatch.Fixture.commandN,hl19,hd,hm,hg19]
      simp [nle,req]) o19]
  generalize (Process.next C6 p19 (.release (req e 19) (.val [.val 12,.val 13])) (envAt (23*e+19+1) [])).1 = p20 at d19 a19 b19 ⊢
  generalize hS20 : S19 ++ [some (.batch (batchAt e x4 x5))] = S20
  have hl20 : S20.length = 23*e+20 := by
    rw [← hS20,List.length_append,hl19]; rfl
  have hg20 : S20.getLast? = some (some (.batch (batchAt e x4 x5))) := by rw [← hS20]; simp
  -- command 20
  obtain ⟨⟨o20,d20⟩,a20,b20⟩ := gs20 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p20 he hcap hia hib hi d19 a19 b19
  rw [chainStep hl20 (by
      have hd : (23*e+20)/23 = e := by omega
      have hm : (23*e+20)%23 = 20 := by omega
      simp only [Dispatch.Fixture.commandN,hl20,hd,hm,hg20]
      simp [nle,req,ne1]) o20]
  generalize (Process.next C6 p20 (.offer (req e 20)) (envAt (23*e+20+1) [])).1 = p21 at d20 a20 b20 ⊢
  generalize hS21 : S20 ++ [some (.document (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))] = S21
  have hl21 : S21.length = 23*e+21 := by
    rw [← hS21,List.length_append,hl20]; rfl
  have hg21 : S21.getLast? = some (some (.document (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))) := by rw [← hS21]; simp
  -- command 21
  obtain ⟨⟨o21,d21⟩,a21,b21⟩ := gs21 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p21 he hcap hia hib hi d20 a20 b20
  rw [chainStep hl21 (by
      have hd : (23*e+21)/23 = e := by omega
      have hm : (23*e+21)%23 = 21 := by omega
      simp only [Dispatch.Fixture.commandN,hl21,hd,hm,hg21]
      simp [nle,req,lt1]) o21]
  generalize (Process.next C6 p21 (.rotate (req e 21) (.val (tick seed (24+e) (Spec.cut (slice x3 0 1088)).chunk))) (envAt (23*e+21+1) [])).1 = p22 at d21 a21 b21 ⊢
  generalize hS22 : S21 ++ [some (.epoch (e+1))] = S22
  have hl22 : S22.length = 23*e+22 := by
    rw [← hS22,List.length_append,hl21]; rfl
  have hg22 : S22.getLast? = some (some (.epoch (e+1))) := by rw [← hS22]; simp
  -- command 22
  obtain ⟨⟨o22,d22⟩,a22,b22⟩ := gs22 n e i ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p22 he hcap hia hib hi d21 a21 b21
  rw [chainStep hl22 (by
      have hd : (23*e+22)/23 = e := by omega
      have hm : (23*e+22)%23 = 22 := by omega
      simp only [Dispatch.Fixture.commandN,hl22,hd,hm,hg22]
      simp [nle]) o22]
  generalize (Process.next C6 p22 (.close) (envAt (23*e+22+1) [])).1 = p23 at d22 a22 b22 ⊢
  generalize hS23 : S22 ++ [none] = S23
  have hl23 : S23.length = 23*e+23 := by
    rw [← hS23,List.length_append,hl22]; rfl
  have hg23 : S23.getLast? = some (none) := by rw [← hS23]; simp
  refine ⟨p23,?_,d22,a22,b22⟩
  subst hS23 hS22 hS21 hS20 hS19 hS18 hS17 hS16 hS15 hS14 hS13 hS12 hS11 hS10 hS9 hS8 hS7 hS6 hS5 hS4 hS3 hS2 hS1
  simp [Dispatch.advance]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
