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

set_option maxHeartbeats 40000000 in
theorem e0s19 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S19 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.release (req 0 19) (.val [.val 12,.val 13])) (envAt 20 [])
    (z.2 = some (.batch (batchAt 0 x4 x5)) ∧ Desc 0 (E0S20 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,E0S11,E0S12,
      E0S13,E0S14,E0S15,E0S16,E0S17,E0S18,E0S19,E0S20,boot,opened,started,received,finished,
      released,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l4,l5,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,slice_merge,
      slice_merge',ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 40000000 in
theorem e0s20 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S20 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    let z := Process.next C6 p (.offer (req 0 20)) (envAt 21 [])
    (z.2 = some (.document (tick seed 24 (Spec.cut (slice x3 0 1088)).chunk)) ∧ Desc 0 (E0S21 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 0 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,E0S11,E0S12,
      E0S13,E0S14,E0S15,E0S16,E0S17,E0S18,E0S19,E0S20,E0S21,boot,opened,started,received,finished,
      released,offered,publish,markOf,anc,bump,handleOf,Nat.zero_add,Option.map_some,
      Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l0,l1,l2,l3,Process.next,
      Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',
      xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,slice_merge,
      slice_merge',ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
