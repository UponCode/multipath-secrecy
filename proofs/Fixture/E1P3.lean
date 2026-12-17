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

set_option maxHeartbeats 40000000 in
theorem e1s19 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S19 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.release (req 1 19) (.val [.val 12,.val 13])) (envAt 43 [])
    (z.2 = some (.batch (batchAt 1 x4 x5)) ∧ Desc 1 (E1S20 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,E1S11,E1S12,
      E1S13,E1S14,E1S15,E1S16,E1S17,E1S18,E1S19,E1S20,bound,opened,started,received,finished,
      released,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l4,l5,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,slice_merge,slice_merge',ticket_six,tickText,
      tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,
      _root_.mark,_root_.code]

set_option maxHeartbeats 40000000 in
theorem e1s20 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (l0 : x0.length = 2192)
    (l1 : x1.length = 2192) (l2 : x2.length = 2192) (l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S20 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    let z := Process.next C6 p (.offer (req 1 20)) (envAt 44 [])
    (z.2 = some (.document (tick seed 25 (Spec.cut (slice x3 0 1088)).chunk)) ∧ Desc 1 (E1S21 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 1 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,E1S11,E1S12,
      E1S13,E1S14,E1S15,E1S16,E1S17,E1S18,E1S19,E1S20,E1S21,bound,opened,started,received,finished,
      released,offered,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,l0,l1,l2,l3,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,slice_merge,slice_merge',ticket_six,tickText,
      tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,
      _root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
