import Fixture.E1S
import Fixture.SimBase
set_option autoImplicit false

/-!
The boundary between epoch 1 and epoch 2.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 16000000 in
/-- After epoch 1 and the close, the process is described by the start of epoch 2, whose
seed is the secret of blocks 8, 9 and 10 of epoch 1. -/
theorem bnd1 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 1 (E1S23 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 1 p) :
    Desc 2 (startSnap 2 (C6.secret (Spec.pads (Spec.cut (slice x0 0 1088)).chunk (Spec.cut (slice x1 0 1088)).chunk (Spec.cut (slice x2 0 1088)).chunk))) p ∧ FarC 2 p := by
  simp only [Desc,FarC,EmptyAt,startSnap,E1S0,E1S1,E1S2,E1S3,E1S4,E1S5,E1S6,E1S7,E1S8,E1S9,E1S10,
      E1S11,E1S12,E1S13,E1S14,E1S15,E1S16,E1S17,E1S18,E1S19,E1S20,E1S21,E1S22,E1S23,bound,opened,
      started,received,finished,released,offered,rotated,closed,publish,markOf,anc,bump,handleOf,
      Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,
      e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,
      e5d,e5e,e5f,e5g,e5h,e5i,e5j,nd,Dispatch.Fixture.newDev,freshDevice,Spec.heir,Spec.closing,
      Spec.pads,
    Spec.receipt,Spec.ticket,Spec.take,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,
    secret_six,receiptKey_six,receiptMasks_six,tick,range8]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
