import Fixture.E0S
import Fixture.SimBase
set_option autoImplicit false

/-!
The boundary between epoch 0 and epoch 1.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 16000000 in
/-- After epoch 0 and the close, the process is described by the start of epoch 1, whose
seed is the secret of blocks 8, 9 and 10 of epoch 0. -/
theorem bnd0 (seed x0 x1 x2 x3 x4 x5 : Bytes) (_len : seed.length = 2272) (_l0 : x0.length = 2192)
    (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192)
    (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (h : Desc 0 (E0S23 seed x0 x1 x2 x3 x4 x5) p) (f : FarC 0 p) :
    Desc 1 (startSnap 1 (C6.secret (Spec.pads (Spec.cut (slice x0 0 1088)).chunk (Spec.cut (slice x1 0 1088)).chunk (Spec.cut (slice x2 0 1088)).chunk))) p ∧ FarC 1 p := by
  simp only [Desc,FarC,EmptyAt,startSnap,E0S0,E0S1,E0S2,E0S3,E0S4,E0S5,E0S6,E0S7,E0S8,E0S9,E0S10,
      E0S11,E0S12,E0S13,E0S14,E0S15,E0S16,E0S17,E0S18,E0S19,E0S20,E0S21,E0S22,E0S23,boot,bound,
      opened,started,received,finished,released,offered,rotated,closed,publish,markOf,anc,bump,
      handleOf,Nat.zero_add,Option.map_some,Option.getD_some] at h f ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨⟨e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j⟩,⟨e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j⟩,⟨e4a,
      e4b,e4c,e4d,e4e,e4f,e4g,e4h,e4i,e4j⟩,⟨e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j⟩⟩ := f
  host_lean [hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb',
      e2a,e2b,e2c,e2d,e2e,e2f,e2g,e2h,e2i,e2j,e3a,e3b,e3c,e3d,e3e,e3f,e3g,e3h,e3i,e3j,e4a,e4b,e4c,
      e4d,e4e,e4f,e4g,e4h,e4i,e4j,e5a,e5b,e5c,e5d,e5e,e5f,e5g,e5h,e5i,e5j,nd,
      Dispatch.Fixture.newDev,freshDevice,Spec.heir,Spec.closing,Spec.pads,
    Spec.receipt,Spec.ticket,Spec.take,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,Spec.frames,
    secret_six,receiptKey_six,receiptMasks_six,tick,range8]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
