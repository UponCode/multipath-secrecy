import Fixture.E3S
set_option autoImplicit false

/-!
Step lemmas of epoch 3. Lemma `e3s{i}` starts from snapshot `E3S{i}`: the translated
controller answers command `i` of the epoch with the stated result and reaches snapshot
`E3S{i+1}`, and the places of later epochs stay empty (`FarC`).
This file was produced mechanically from one template per command kind.
Lean checks every proof in it.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 40000000 in
theorem e3s19 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (l4 : x4.length = 2192) (l5 : x5.length = 2192) (p : Process)
    (h : Desc 3 (E3S19 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 3 p) :
    let z := Process.next C6 p (.release (req 3 19) (.val [.val 12,.val 13])) (envAt 89 [])
    (z.2 = some (.batch (batchAt 3 x4 x5)) ∧ Desc 3 (E3S20 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 3 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E3S0,E3S1,E3S2,E3S3,E3S4,E3S5,E3S6,E3S7,E3S8,E3S9,E3S10,E3S11,E3S12,
      E3S13,E3S14,E3S15,E3S16,E3S17,E3S18,E3S19,E3S20,bound,opened,started,received,finished,
      released,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,l4,l5,Process.next,Command.run,envAt,
      Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,
      range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,
      Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,
      receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,
      xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,slice_merge,slice_merge',
      ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,receipt_length,
      padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 40000000 in
theorem e3s20 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 3 (E3S20 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 3 p) :
    let z := Process.next C6 p (.revoke) (envAt 90 [])
    (z.2 = none ∧ Desc 3 (E3S21 seed x0 x1 x2 x3 x4 x5) z.1) ∧ FarC 3 z.1 := by
  intro z
  simp only [Desc,FarC,EmptyAt,E3S0,E3S1,E3S2,E3S3,E3S4,E3S5,E3S6,E3S7,E3S8,E3S9,E3S10,E3S11,E3S12,
      E3S13,E3S14,E3S15,E3S16,E3S17,E3S18,E3S19,E3S20,E3S21,bound,opened,started,received,finished,
      released,revokedS,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩ := f
  host_lean [z,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,Process.next,Command.run,envAt,Dispatch.Fixture.env,
      List.map,World.lost,nd,Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,
      Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,
      Spec.closing,Spec.heir,Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,
      pieces,batchOf,batchAt,tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,
      slice_append_right,slice_full,xor_zero16,slice_merge,slice_merge',ticket_six,tickText,
      tickText_length,slice_padded,range3,slice_cons,receipt_length,padded_length,_root_.bigEndian,
      _root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
