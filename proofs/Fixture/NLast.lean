import Fixture.NBase
set_option autoImplicit false

/-!
Step lemmas `gl20` to `gl22` of the last epoch (`e + 1 = cap`): the revocation and the two
closes. Derived from the lemmas of epoch 3 of the four-epoch fixture by a script that is not
part of the repository; Lean checks every proof.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem gl20 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hcap : e + 1 = cap) (_hia : ia ≠ 0) (_hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES20 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.revoke) (envAt (23*e+20+1) [])
    (z.2 = none ∧
      Desc e (ESL21 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 20).toNat = 21 * e + 20 := by omega
  have s1 : ¬ (9223372036854775788 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  have c1 : cap ≤ e + 1 := by omega
  have c2 : ¬ (e + 1 < cap) := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,ES16,
      ES17,ES18,ES19,ES20,ESL21,boundG,opened,started,received,finished,released,revokedS,publish,
      markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,c1,c2,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',Process.next,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,
      bj,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,
      xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,
      slice_merge,slice_merge',ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gl21 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hcap : e + 1 = cap) (_hia : ia ≠ 0) (_hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ESL21 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.close) (envAt (23*e+21+1) [])
    (z.2 = none ∧
      Desc e (ESL22 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 21).toNat = 21 * e + 21 := by omega
  have s1 : ¬ (9223372036854775787 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  have c1 : cap ≤ e + 1 := by omega
  have c2 : ¬ (e + 1 < cap) := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,ES16,
      ES17,ES18,ES19,ES20,ESL21,ESL22,boundG,opened,started,received,finished,released,closed,
      revokedS,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,c1,c2,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',Process.next,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,
      bj,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,
      xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,
      slice_merge,slice_merge',ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gl22 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hcap : e + 1 = cap) (_hia : ia ≠ 0) (_hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ESL22 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.close) (envAt (23*e+22+1) [])
    (z.2 = none ∧
      Desc e (ESL23 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 22).toNat = 21 * e + 22 := by omega
  have s1 : ¬ (9223372036854775786 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  have c1 : cap ≤ e + 1 := by omega
  have c2 : ¬ (e + 1 < cap) := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,ES16,
      ES17,ES18,ES19,ES20,ESL21,ESL22,ESL23,boundG,opened,started,received,finished,released,
      closed,revokedS,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,c1,c2,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',Process.next,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,
      bj,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,Dispatch.Fixture.newDev,
      freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,Spec.grant,Spec.cut,
      Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,Spec.pads,secret_six,
      receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,tick,xor_back,
      xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,xor_zero16,
      slice_merge,slice_merge',ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
