import Fixture.E2S
set_option autoImplicit false

/-!
Step lemmas of epoch 2. Lemma `e2s{i}` starts from snapshot `E2S{i}`: the translated
controller answers command `i` of the epoch with the stated result and reaches snapshot
`E2S{i+1}`, and the places of later epochs stay empty (`FarC`).
This file was produced mechanically from one template per command kind.
Lean checks every proof in it.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem e2s13 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S13 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.start (req 2 13)) (envAt 60 [x4])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2]) ∧ Desc 2 (E2S14 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,bound,opened,started,received,finished,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l4,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e2s14 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S14 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.receive (req 2 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt 61 [])
    (z.2 = some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) ∧ Desc 2 (E2S15 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,E2S15,bound,opened,started,received,finished,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l4,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e2s15 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S15 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.finish (req 2 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt 62 [])
    (z.2 = some (.verdict true) ∧ Desc 2 (E2S16 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,E2S15,E2S16,bound,opened,started,received,finished,publish,markOf,anc,bump,
      handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l4,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e2s16 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S16 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.start (req 2 16)) (envAt 63 [x5])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2]) ∧ Desc 2 (E2S17 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,E2S15,E2S16,E2S17,bound,opened,started,received,finished,publish,markOf,anc,bump,
      handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l5,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e2s17 (seed x0 x1 x2 x3 x4 x5 : Bytes) (len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S17 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.receive (req 2 17) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2224 2240) 13 x5).2])) (envAt 64 [])
    (z.2 = some (.reply (some (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) ∧ Desc 2 (E2S18 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,E2S15,E2S16,E2S17,E2S18,bound,opened,started,received,finished,publish,markOf,anc,
      bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,len,l5,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem e2s18 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S18 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    let z := Process.next C6 p (.finish (req 2 18) (.val (word 13 ++ (Spec.cut (slice x5 0 1088)).ack))) (envAt 65 [])
    (z.2 = some (.verdict true) ∧ Desc 2 (E2S19 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 2 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,E2S11,E2S12,
      E2S13,E2S14,E2S15,E2S16,E2S17,E2S18,E2S19,bound,opened,started,received,finished,publish,
      markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l5,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
