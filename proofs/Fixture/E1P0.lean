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
theorem e1s0 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S0 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.construct (.val 1)) (envAt 24 [])
    (z.2 = none ∧ Desc 1 (E1S1 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,bound,opened,publish,markOf,anc,handleOf,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,
      World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,
      Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,
      Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,
      batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,
      slice_full,xor_zero16,slice_merge,slice_merge',ticket_six,tickText,tickText_length,
      slice_padded,range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,
      _root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s1 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S1 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.start (req 1 1)) (envAt 25 [x0])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2]) ∧ Desc 1 (E1S2 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,bound,opened,started,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l0,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s2 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S2 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.receive (req 1 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt 26 [])
    (z.2 = some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) ∧ Desc 1 (E1S3 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,bound,opened,started,received,publish,markOf,anc,
      bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l0,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s3 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S3 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.finish (req 1 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt 27 [])
    (z.2 = some (.verdict true) ∧ Desc 1 (E1S4 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,bound,opened,started,received,finished,
      publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l0,Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,
      World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,
      Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,
      Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,
      batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,
      slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s4 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S4 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.start (req 1 4)) (envAt 28 [x1])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2]) ∧ Desc 1 (E1S5 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,bound,opened,started,received,finished,
      publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l1,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s5 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S5 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.receive (req 1 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt 29 [])
    (z.2 = some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) ∧ Desc 1 (E1S6 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,bound,opened,started,received,
      finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l1,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,
      range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e1s6 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S6 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.finish (req 1 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt 30 [])
    (z.2 = some (.verdict true) ∧ Desc 1 (E1S7 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,bound,opened,started,
      received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l1,Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,
      World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,
      Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,
      Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,
      batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,
      slice_full,xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
