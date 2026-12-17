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
theorem e0s0 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S0 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.construct (.val 1)) (envAt 1 [])
    (z.2 = none ∧ Desc 0 (E0S1 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,boot,opened,publish,markOf,anc,handleOf,Nat.zero_add,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,Process.next,Command.run,
      envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,
      range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,
      Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,
      receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,
      xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,slice_merge,slice_merge',
      ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s1 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S1 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.start (req 0 1)) (envAt 2 [x0])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2]) ∧ Desc 0 (E0S2 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,boot,opened,started,publish,markOf,anc,bump,handleOf,
      Nat.zero_add,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l0,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s2 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S2 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.receive (req 0 2) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2144 2160) 8 x0).2])) (envAt 3 [])
    (z.2 = some (.reply (some (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) ∧ Desc 0 (E0S3 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,boot,opened,started,received,publish,markOf,anc,
      bump,handleOf,Nat.zero_add,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l0,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s3 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S3 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.finish (req 0 3) (.val (word 8 ++ (Spec.cut (slice x0 0 1088)).ack))) (envAt 4 [])
    (z.2 = some (.verdict true) ∧ Desc 0 (E0S4 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,boot,opened,started,received,finished,
      publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l0,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s4 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S4 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.start (req 0 4)) (envAt 5 [x1])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2]) ∧ Desc 0 (E0S5 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,boot,opened,started,received,finished,
      publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l1,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s5 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S5 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.receive (req 0 5) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2160 2176) 9 x1).2])) (envAt 6 [])
    (z.2 = some (.reply (some (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) ∧ Desc 0 (E0S6 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,boot,opened,started,received,
      finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l1,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e0s6 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S6 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.finish (req 0 6) (.val (word 9 ++ (Spec.cut (slice x1 0 1088)).ack))) (envAt 7 [])
    (z.2 = some (.verdict true) ∧ Desc 0 (E0S7 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,boot,opened,started,received,
      finished,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l1,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,ticket_six,
      tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,
      _root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
