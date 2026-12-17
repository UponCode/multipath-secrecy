import Fixture.E1P0
import Fixture.E1P1
import Fixture.E1P2
import Fixture.E1P3
import Fixture.E1P4
import Fixture.E1P5
set_option autoImplicit false

/-!
Epoch 1 of the fixed client: `epoch1` composes the 23 step lemmas into one run of the
dispatcher over the slots of the epoch.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem epoch1 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192) (l4 : x4.length = 2192)
    (l5 : x5.length = 2192) (p : Process)
    (pre : List (Option Shown)) (hpre : pre.length = 23*1)
    (h : Desc 1 (E1S0 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    ∃ p', Dispatch.advance Dispatch.Fixture.fixed ⟨p,pre,false⟩
        (Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] []) =
        ⟨p',pre ++ [none,some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2]),some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2]),some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2]),some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]),some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2]),some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))),some (.verdict true),some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2]),some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))),some (.verdict true),some (.batch (batchAt 1 x4 x5)),some (.document (tick seed 25 (Spec.cut (slice x3 0 1088)).chunk)),some (.epoch 2),none],false⟩ ∧ Desc 1 (E1S23 seed x0 x1 x2 x3 x4 x5) p' ∧ FarC 1 p' := by
  have dist : Dispatch.distribute Dispatch.Fixture.slots [x0,x1,x2,x3,x4,x5] [] =
      [[],[x0],[],[],[x1],[],[],[x2],[],[],[x3],[],[],[x4],[],[],[x5],[],[],[],[],[],[]] := rfl
  rw [dist]
  obtain ⟨⟨o0,d0⟩,f0⟩ := e1s0 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p h f
  rw [adv_one _ _ _ (.construct (.val 1)) rfl (by simp [Dispatch.Fixture.command,hpre])]
  simp only [hpre] at o0 ⊢
  rw [o0]
  generalize (Process.next C6 p (.construct (.val 1)) (envAt 24 [])).1 = p1 at d0 f0 ⊢
  obtain ⟨⟨o1,d1⟩,f1⟩ := e1s1 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p1 d0 f0
  rw [adv_one _ _ _ (.start (req 1 1)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o1 ⊢
  rw [o1]
  generalize (Process.next C6 p1 (.start (req 1 1)) (envAt 25 [x0])).1 = p2 at d1 f1 ⊢
  obtain ⟨⟨o2,d2⟩,f2⟩ := e1s2 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p2 d1 f1
  rw [adv_one _ _ _ (.receive (req 1 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o2 ⊢
  rw [o2]
  generalize (Process.next C6 p2 (.receive (req 1 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt 26 [])).1 = p3 at d2 f2 ⊢
  obtain ⟨⟨o3,d3⟩,f3⟩ := e1s3 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p3 d2 f2
  rw [adv_one _ _ _ (.finish (req 1 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o3 ⊢
  rw [o3]
  generalize (Process.next C6 p3 (.finish (req 1 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt 27 [])).1 = p4 at d3 f3 ⊢
  obtain ⟨⟨o4,d4⟩,f4⟩ := e1s4 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p4 d3 f3
  rw [adv_one _ _ _ (.start (req 1 4)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o4 ⊢
  rw [o4]
  generalize (Process.next C6 p4 (.start (req 1 4)) (envAt 28 [x1])).1 = p5 at d4 f4 ⊢
  obtain ⟨⟨o5,d5⟩,f5⟩ := e1s5 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p5 d4 f4
  rw [adv_one _ _ _ (.receive (req 1 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o5 ⊢
  rw [o5]
  generalize (Process.next C6 p5 (.receive (req 1 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt 29 [])).1 = p6 at d5 f5 ⊢
  obtain ⟨⟨o6,d6⟩,f6⟩ := e1s6 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p6 d5 f5
  rw [adv_one _ _ _ (.finish (req 1 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o6 ⊢
  rw [o6]
  generalize (Process.next C6 p6 (.finish (req 1 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt 30 [])).1 = p7 at d6 f6 ⊢
  obtain ⟨⟨o7,d7⟩,f7⟩ := e1s7 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p7 d6 f6
  rw [adv_one _ _ _ (.start (req 1 7)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o7 ⊢
  rw [o7]
  generalize (Process.next C6 p7 (.start (req 1 7)) (envAt 31 [x2])).1 = p8 at d7 f7 ⊢
  obtain ⟨⟨o8,d8⟩,f8⟩ := e1s8 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p8 d7 f7
  rw [adv_one _ _ _ (.receive (req 1 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o8 ⊢
  rw [o8]
  generalize (Process.next C6 p8 (.receive (req 1 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt 32 [])).1 = p9 at d8 f8 ⊢
  obtain ⟨⟨o9,d9⟩,f9⟩ := e1s9 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p9 d8 f8
  rw [adv_one _ _ _ (.finish (req 1 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o9 ⊢
  rw [o9]
  generalize (Process.next C6 p9 (.finish (req 1 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt 33 [])).1 = p10 at d9 f9 ⊢
  obtain ⟨⟨o10,d10⟩,f10⟩ := e1s10 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p10 d9 f9
  rw [adv_one _ _ _ (.start (req 1 10)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o10 ⊢
  rw [o10]
  generalize (Process.next C6 p10 (.start (req 1 10)) (envAt 34 [x3])).1 = p11 at d10 f10 ⊢
  obtain ⟨⟨o11,d11⟩,f11⟩ := e1s11 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p11 d10 f10
  rw [adv_one _ _ _ (.receive (req 1 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o11 ⊢
  rw [o11]
  generalize (Process.next C6 p11 (.receive (req 1 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt 35 [])).1 = p12 at d11 f11 ⊢
  obtain ⟨⟨o12,d12⟩,f12⟩ := e1s12 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p12 d11 f11
  rw [adv_one _ _ _ (.finish (req 1 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o12 ⊢
  rw [o12]
  generalize (Process.next C6 p12 (.finish (req 1 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt 36 [])).1 = p13 at d12 f12 ⊢
  obtain ⟨⟨o13,d13⟩,f13⟩ := e1s13 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p13 d12 f12
  rw [adv_one _ _ _ (.start (req 1 13)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o13 ⊢
  rw [o13]
  generalize (Process.next C6 p13 (.start (req 1 13)) (envAt 37 [x4])).1 = p14 at d13 f13 ⊢
  obtain ⟨⟨o14,d14⟩,f14⟩ := e1s14 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p14 d13 f13
  rw [adv_one _ _ _ (.receive (req 1 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o14 ⊢
  rw [o14]
  generalize (Process.next C6 p14 (.receive (req 1 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt 38 [])).1 = p15 at d14 f14 ⊢
  obtain ⟨⟨o15,d15⟩,f15⟩ := e1s15 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p15 d14 f14
  rw [adv_one _ _ _ (.finish (req 1 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o15 ⊢
  rw [o15]
  generalize (Process.next C6 p15 (.finish (req 1 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt 39 [])).1 = p16 at d15 f15 ⊢
  obtain ⟨⟨o16,d16⟩,f16⟩ := e1s16 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p16 d15 f15
  rw [adv_one _ _ _ (.start (req 1 16)) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o16 ⊢
  rw [o16]
  generalize (Process.next C6 p16 (.start (req 1 16)) (envAt 40 [x5])).1 = p17 at d16 f16 ⊢
  obtain ⟨⟨o17,d17⟩,f17⟩ := e1s17 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p17 d16 f16
  rw [adv_one _ _ _ (.receive (req 1 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o17 ⊢
  rw [o17]
  generalize (Process.next C6 p17 (.receive (req 1 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,
      .val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt 41 [])).1 = p18 at d17 f17 ⊢
  obtain ⟨⟨o18,d18⟩,f18⟩ := e1s18 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p18 d17 f17
  rw [adv_one _ _ _ (.finish (req 1 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o18 ⊢
  rw [o18]
  generalize (Process.next C6 p18 (.finish (req 1 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt 42 [])).1 = p19 at d18 f18 ⊢
  obtain ⟨⟨o19,d19⟩,f19⟩ := e1s19 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p19 d18 f18
  rw [adv_one _ _ _ (.release (req 1 19) (.val [.val 12,.val 13])) rfl (by simp [Dispatch.Fixture.command,hpre,req])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o19 ⊢
  rw [o19]
  generalize (Process.next C6 p19 (.release (req 1 19) (.val [.val 12,
      .val 13])) (envAt 43 [])).1 = p20 at d19 f19 ⊢
  obtain ⟨⟨o20,d20⟩,f20⟩ := e1s20 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p20 d19 f19
  rw [adv_one _ _ _ (.offer (req 1 20)) rfl (by simp [Dispatch.Fixture.command,hpre,req])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o20 ⊢
  rw [o20]
  generalize (Process.next C6 p20 (.offer (req 1 20)) (envAt 44 [])).1 = p21 at d20 f20 ⊢
  obtain ⟨⟨o21,d21⟩,f21⟩ := e1s21 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p21 d20 f20
  rw [adv_one _ _ _ (.rotate (req 1 21) (.val (tick seed 25 (Spec.cut (slice x3 0 1088)).chunk))) rfl (by simp [Dispatch.Fixture.command,hpre,req,List.getLast?_append])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o21 ⊢
  rw [o21]
  generalize (Process.next C6 p21 (.rotate (req 1 21) (.val (tick seed 25 (Spec.cut (slice x3 0 1088)).chunk))) (envAt 45 [])).1 = p22 at d21 f21 ⊢
  obtain ⟨⟨o22,d22⟩,f22⟩ := e1s22 seed x0 x1 x2 x3 x4 x5 len l0 l1 l2 l3 l4 l5 p22 d21 f21
  rw [adv_one _ _ _ (.close) rfl (by simp [Dispatch.Fixture.command,hpre])]
  simp only [List.length_append,List.length_cons,List.length_nil,hpre] at o22 ⊢
  rw [o22]
  generalize (Process.next C6 p22 (.close) (envAt 46 [])).1 = p23 at d22 f22 ⊢
  exact ⟨p23,by simp [Dispatch.advance],d22,f22⟩

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
