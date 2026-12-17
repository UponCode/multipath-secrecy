import Fixture.E1S
set_option autoImplicit false

/-!
Step lemmas of epoch 1. Lemma `e1s{i}` starts from snapshot `E1S{i}`: the translated
controller answers command `i` of the epoch with the stated result and reaches snapshot
`E1S{i+1}`, and the places of later epochs stay empty (`FarC`).
This file was produced mechanically from one template per command kind.
Lean checks every proof in it.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem e1s7 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S7 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.start (req 1 7)) (envAt 31 [x2])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2]) ∧ Desc 1 (E1S8 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,bound,opened,started,
      received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l2,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s8 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S8 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.receive (req 1 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt 32 [])
    (z.2 = some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) ∧ Desc 1 (E1S9 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,bound,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l2,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s9 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S9 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.finish (req 1 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt 33 [])
    (z.2 = some (.verdict true) ∧ Desc 1 (E1S10 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,bound,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l2,Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,
      World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,
      Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,
      Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,
      batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,
      slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s10 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S10 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.start (req 1 10)) (envAt 34 [x3])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]) ∧ Desc 1 (E1S11 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,E1S11,bound,
      opened,started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l3,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s11 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S11 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.receive (req 1 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt 35 [])
    (z.2 = some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) ∧ Desc 1 (E1S12 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,E1S11,E1S12,
      bound,opened,started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l3,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s12 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S12 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.finish (req 1 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt 36 [])
    (z.2 = some (.verdict true) ∧ Desc 1 (E1S13 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,E1S11,E1S12,
      E1S13,bound,opened,started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l3,Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,
      World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,
      Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,
      Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,
      batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,
      slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
