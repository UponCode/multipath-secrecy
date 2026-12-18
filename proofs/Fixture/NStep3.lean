import Fixture.NBase
set_option autoImplicit false

/-!
Step lemmas `gs{j}` of epoch `e`, for any `e`: from snapshot `ES{j}` the translated controller
answers command `j` with the stated result and reaches `ES{j+1}`; the places `e + 2` and `i`
stay empty. Derived from the step lemmas of the four-epoch fixture by a script that is not part
of the repository: numbers that change between epochs became linear functions of `e`. Their
correctness rests only on Lean's check for a symbolic `e`. Facts about `e` that the controller
checks (request serial below `2^63`, label width, and, where a lemma takes it, the session cap)
are derived by `omega` from the hypotheses.
-/

namespace Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix

set_option maxHeartbeats 8000000 in
theorem gs12 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES12 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.finish (req e 12) (.val (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) (envAt (23*e+12+1) [])
    (z.2 = some (.verdict true) ∧
      Desc e (ES13 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 12).toNat = 21 * e + 12 := by omega
  have s1 : ¬ (9223372036854775796 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,boundG,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',l3,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs13 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES13 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.start (req e 13)) (envAt (23*e+13+1) [x4])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2]) ∧
      Desc e (ES14 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 13).toNat = 21 * e + 13 := by omega
  have s1 : ¬ (9223372036854775795 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,boundG,opened,
      started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',len,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,l4,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs14 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES14 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.receive (req e 14) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2208 2224) 12 x4).2])) (envAt (23*e+14+1) [])
    (z.2 = some (.reply (some (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) ∧
      Desc e (ES15 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 14).toNat = 21 * e + 14 := by omega
  have s1 : ¬ (9223372036854775794 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,boundG,
      opened,started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',len,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,l4,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs15 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (_l3 : x3.length = 2192) (l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES15 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.finish (req e 15) (.val (word 12 ++ (Spec.cut (slice x4 0 1088)).ack))) (envAt (23*e+15+1) [])
    (z.2 = some (.verdict true) ∧
      Desc e (ES16 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 15).toNat = 21 * e + 15 := by omega
  have s1 : ¬ (9223372036854775793 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,ES13,ES14,ES15,ES16,
      boundG,opened,started,received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,
      Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',l4,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
