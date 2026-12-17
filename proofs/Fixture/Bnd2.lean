import Fixture.E2S
import Fixture.SimBase
set_option autoImplicit false

/-!
The boundary between epoch 2 and epoch 3.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 16000000 in
/-- After epoch 2 and the close, the process is described by the start of epoch 3, whose
seed is the secret of blocks 8, 9 and 10 of epoch 2. -/
theorem bnd2 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 2 (E2S23 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 2 p) :
    Desc 3 (startSnap 3 (C6.secret (Spec.pads (Spec.cut (slice x0 0 1088)).chunk (Spec.cut (slice x1 0 1088)).chunk (Spec.cut (slice x2 0 1088)).chunk))) p ∧ FarC 3 p := by
  simp only [Desc,FarC,EmptyAt,startSnap,E2S0,E2S1,E2S2,E2S3,E2S4,E2S5,E2S6,E2S7,E2S8,E2S9,E2S10,
      E2S11,E2S12,E2S13,E2S14,E2S15,E2S16,E2S17,E2S18,E2S19,E2S20,E2S21,E2S22,E2S23,bound,opened,
      started,received,finished,released,offered,rotated,closed,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,nd,
      Dispatch.Fixture.newDev,freshDevice,Spec.heir,Spec.closing,Spec.pads,
    Spec.receipt,Spec.ticket,Spec.take,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,
    secret_six,receiptKey_six,receiptMasks_six,tick,range8]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
