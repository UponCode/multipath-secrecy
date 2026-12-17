import Fixture.E2P0
import Fixture.E2P1
import Fixture.E2P2
import Fixture.E2P3
import Fixture.E2P4
import Fixture.E2P5
set_option autoImplicit false

/-!
Epoch 2 of the fixed client: `epoch2` composes the 23 step lemmas into one run of the
dispatcher over the slots of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem epoch2 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192) (l4 : x4.length = 2192)
    (l5 : x5.length = 2192) (p : Process)
    (pre : List (Option Shown)) (hpre : pre.length = 23*2)
    (h : Desc 2 (E2S0 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    ∃ p', Dispatch.advance Dispatch.Fixture.fixed ⟨p,pre,false⟩
        (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) =
        ⟨p',pre ++ [none,some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2]),some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2]),some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2]),some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]),some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2]),some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2]),some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))),some (.verdict true),some (.batch (batchAt 2 x4 x5)),some (.document (tick seed 26 (Spec.cut (slice x3 0 1088)).chunk)),some (.epoch 3),none],false⟩ ∧ Desc 2 (E2S23 seed x0 x1 x2 x3 x4 x5) p' ∧ FarC 2 p' := by
  have dist : Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] [] =
      [[],[x0],[],[],[x1],[],[],[x2],[],[],[x3],[],[],[x4],[],[],[x5],[],[],[],[],[],[]] := rfl
  rw [dist]
  obtain ⟨⟨o0,d0⟩,f0⟩ := e2s0 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p h f
  rw [adv_one _ _ _ (.construct (.val 1)) rfl (by simp [Dispatch.Fixture.command,hpre])]
  simp only [hpre] at o0 ⊢
  rw [o0]
  generalize (Process.next C6 p (.construct (.val 1)) (envAt 47 [])).1 = p1 at d0 f0 ⊢
  obtain ⟨⟨o1,d1⟩,f1⟩ := e2s1 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p1 d0 f0
  rw [adv_one _ _ _ (.start (req 2 1)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o1 ⊢
  rw [o1]
  generalize (Process.next C6 p1 (.start (req 2 1)) (envAt 48 [x0])).1 = p2 at d1 f1 ⊢
  obtain ⟨⟨o2,d2⟩,f2⟩ := e2s2 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p2 d1 f1
  rw [adv_one _ _ _ (.receive (req 2 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o2 ⊢
  rw [o2]
  generalize (Process.next C6 p2 (.receive (req 2 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt 49 [])).1 = p3 at d2 f2 ⊢
  obtain ⟨⟨o3,d3⟩,f3⟩ := e2s3 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p3 d2 f2
  rw [adv_one _ _ _ (.finish (req 2 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o3 ⊢
  rw [o3]
  generalize (Process.next C6 p3 (.finish (req 2 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt 50 [])).1 = p4 at d3 f3 ⊢
  obtain ⟨⟨o4,d4⟩,f4⟩ := e2s4 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p4 d3 f3
  rw [adv_one _ _ _ (.start (req 2 4)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o4 ⊢
  rw [o4]
  generalize (Process.next C6 p4 (.start (req 2 4)) (envAt 51 [x1])).1 = p5 at d4 f4 ⊢
  obtain ⟨⟨o5,d5⟩,f5⟩ := e2s5 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p5 d4 f4
  rw [adv_one _ _ _ (.receive (req 2 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o5 ⊢
  rw [o5]
  generalize (Process.next C6 p5 (.receive (req 2 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt 52 [])).1 = p6 at d5 f5 ⊢
  obtain ⟨⟨o6,d6⟩,f6⟩ := e2s6 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p6 d5 f5
  rw [adv_one _ _ _ (.finish (req 2 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o6 ⊢
  rw [o6]
  generalize (Process.next C6 p6 (.finish (req 2 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt 53 [])).1 = p7 at d6 f6 ⊢
  obtain ⟨⟨o7,d7⟩,f7⟩ := e2s7 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p7 d6 f6
  rw [adv_one _ _ _ (.start (req 2 7)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o7 ⊢
  rw [o7]
  generalize (Process.next C6 p7 (.start (req 2 7)) (envAt 54 [x2])).1 = p8 at d7 f7 ⊢
  obtain ⟨⟨o8,d8⟩,f8⟩ := e2s8 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p8 d7 f7
  rw [adv_one _ _ _ (.receive (req 2 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o8 ⊢
  rw [o8]
  generalize (Process.next C6 p8 (.receive (req 2 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt 55 [])).1 = p9 at d8 f8 ⊢
  obtain ⟨⟨o9,d9⟩,f9⟩ := e2s9 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p9 d8 f8
  rw [adv_one _ _ _ (.finish (req 2 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o9 ⊢
  rw [o9]
  generalize (Process.next C6 p9 (.finish (req 2 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt 56 [])).1 = p10 at d9 f9 ⊢
  obtain ⟨⟨o10,d10⟩,f10⟩ := e2s10 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p10 d9 f9
  rw [adv_one _ _ _ (.start (req 2 10)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o10 ⊢
  rw [o10]
  generalize (Process.next C6 p10 (.start (req 2 10)) (envAt 57 [x3])).1 = p11 at d10 f10 ⊢
  obtain ⟨⟨o11,d11⟩,f11⟩ := e2s11 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p11 d10 f10
  rw [adv_one _ _ _ (.receive (req 2 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o11 ⊢
  rw [o11]
  generalize (Process.next C6 p11 (.receive (req 2 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt 58 [])).1 = p12 at d11 f11 ⊢
  obtain ⟨⟨o12,d12⟩,f12⟩ := e2s12 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p12 d11 f11
  rw [adv_one _ _ _ (.finish (req 2 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o12 ⊢
  rw [o12]
  generalize (Process.next C6 p12 (.finish (req 2 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt 59 [])).1 = p13 at d12 f12 ⊢
  obtain ⟨⟨o13,d13⟩,f13⟩ := e2s13 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p13 d12 f12
  rw [adv_one _ _ _ (.start (req 2 13)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o13 ⊢
  rw [o13]
  generalize (Process.next C6 p13 (.start (req 2 13)) (envAt 60 [x4])).1 = p14 at d13 f13 ⊢
  obtain ⟨⟨o14,d14⟩,f14⟩ := e2s14 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p14 d13 f13
  rw [adv_one _ _ _ (.receive (req 2 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o14 ⊢
  rw [o14]
  generalize (Process.next C6 p14 (.receive (req 2 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt 61 [])).1 = p15 at d14 f14 ⊢
  obtain ⟨⟨o15,d15⟩,f15⟩ := e2s15 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p15 d14 f14
  rw [adv_one _ _ _ (.finish (req 2 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o15 ⊢
  rw [o15]
  generalize (Process.next C6 p15 (.finish (req 2 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt 62 [])).1 = p16 at d15 f15 ⊢
  obtain ⟨⟨o16,d16⟩,f16⟩ := e2s16 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p16 d15 f15
  rw [adv_one _ _ _ (.start (req 2 16)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o16 ⊢
  rw [o16]
  generalize (Process.next C6 p16 (.start (req 2 16)) (envAt 63 [x5])).1 = p17 at d16 f16 ⊢
  obtain ⟨⟨o17,d17⟩,f17⟩ := e2s17 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p17 d16 f16
  rw [adv_one _ _ _ (.receive (req 2 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o17 ⊢
  rw [o17]
  generalize (Process.next C6 p17 (.receive (req 2 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt 64 [])).1 = p18 at d17 f17 ⊢
  obtain ⟨⟨o18,d18⟩,f18⟩ := e2s18 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p18 d17 f17
  rw [adv_one _ _ _ (.finish (req 2 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o18 ⊢
  rw [o18]
  generalize (Process.next C6 p18 (.finish (req 2 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt 65 [])).1 = p19 at d18 f18 ⊢
  obtain ⟨⟨o19,d19⟩,f19⟩ := e2s19 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p19 d18 f18
  rw [adv_one _ _ _ (.release (req 2 19) (.val [.val 12,.val 13])) rfl (by simp [Dispatch.Fixture.command,hpre,req])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o19 ⊢
  rw [o19]
  generalize (Process.next C6 p19 (.release (req 2 19) (.val [.val 12,
      .val 13])) (envAt 66 [])).1 = p20 at d19 f19 ⊢
  obtain ⟨⟨o20,d20⟩,f20⟩ := e2s20 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p20 d19 f19
  rw [adv_one _ _ _ (.offer (req 2 20)) rfl (by simp [Dispatch.Fixture.command,hpre,req])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o20 ⊢
  rw [o20]
  generalize (Process.next C6 p20 (.offer (req 2 20)) (envAt 67 [])).1 = p21 at d20 f20 ⊢
  obtain ⟨⟨o21,d21⟩,f21⟩ := e2s21 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p21 d20 f20
  rw [adv_one _ _ _ (.rotate (req 2 21) (.val (tick seed 26 (Spec.cut (slice x3 0 1088)).chunk))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o21 ⊢
  rw [o21]
  generalize (Process.next C6 p21 (.rotate (req 2 21) (.val (tick seed 26 (Spec.cut (slice x3 0 1088)).chunk))) (envAt 68 [])).1 = p22 at d21 f21 ⊢
  obtain ⟨⟨o22,d22⟩,f22⟩ := e2s22 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p22 d21 f21
  rw [adv_one _ _ _ (.close) rfl (by simp [Dispatch.Fixture.command,hpre])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o22 ⊢
  rw [o22]
  generalize (Process.next C6 p22 (.close) (envAt 69 [])).1 = p23 at d22 f22 ⊢
  exact ⟨p23,by simp [Dispatch.advance],d22,f22⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
