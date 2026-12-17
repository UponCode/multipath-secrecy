import Fixture.E0S
set_option autoImplicit false

/-!
Step lemmas of epoch 0. Lemma `e0s{i}` starts from snapshot `E0S{i}`: the translated
controller answers command `i` of the epoch with the stated result and reaches snapshot
`E0S{i+1}`, and the places of later epochs stay empty (`FarC`).
This file was produced mechanically from one template per command kind.
Lean checks every proof in it.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem e0s7 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S7 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.start (req 0 7)) (envAt 8 [x2])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2]) ∧ Desc 0 (E0S8 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,boot,opened,started,
      received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l2,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s8 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S8 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.receive (req 0 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt 9 [])
    (z.2 = some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) ∧ Desc 0 (E0S9 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,boot,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l2,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s9 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S9 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.finish (req 0 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt 10 [])
    (z.2 = some (.verdict true) ∧ Desc 0 (E0S10 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,boot,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l2,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s10 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S10 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.start (req 0 10)) (envAt 11 [x3])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]) ∧ Desc 0 (E0S11 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,E0S11,boot,
      opened,started,received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l3,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s11 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S11 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.receive (req 0 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt 12 [])
    (z.2 = some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) ∧ Desc 0 (E0S12 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,E0S11,E0S12,
      boot,opened,started,received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l3,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s12 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S12 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.finish (req 0 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt 13 [])
    (z.2 = some (.verdict true) ∧ Desc 0 (E0S13 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,E0S11,E0S12,
      E0S13,boot,opened,started,received,finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l3,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
