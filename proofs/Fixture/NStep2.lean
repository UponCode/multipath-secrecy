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
theorem gs8 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES8 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.receive (req e 8) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2176 2192) 10 x2).2])) (envAt (23*e+8+1) [])
    (z.2 = some (.reply (some (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) ∧
      Desc e (ES9 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 8).toNat = 21 * e + 8 := by omega
  have s1 : ¬ (9223372036854775800 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,boundG,opened,started,received,
      finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',len,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,l2,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs9 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (_len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (l2 : x2.length = 2192) (_l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES9 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.finish (req e 9) (.val (word 10 ++ (Spec.cut (slice x2 0 1088)).ack))) (envAt (23*e+9+1) [])
    (z.2 = some (.verdict true) ∧
      Desc e (ES10 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 9).toNat = 21 * e + 9 := by omega
  have s1 : ¬ (9223372036854775799 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,boundG,opened,started,received,
      finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',l2,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs10 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES10 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.start (req e 10)) (envAt (23*e+10+1) [x3])
    (z.2 = some (.frames [(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,(Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2]) ∧
      Desc e (ES11 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 10).toNat = 21 * e + 10 := by omega
  have s1 : ¬ (9223372036854775798 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,boundG,opened,started,
      received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',len,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,l3,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

set_option maxHeartbeats 8000000 in
theorem gs11 (cap e i ia ib prior pend own m : Nat) (spent : List (Nat × Nat)) (seed x0 x1 x2 x3 x4 x5 : Bytes)
    (len : seed.length = 2272) (_l0 : x0.length = 2192) (_l1 : x1.length = 2192) (_l2 : x2.length = 2192) (l3 : x3.length = 2192) (_l4 : x4.length = 2192) (_l5 : x5.length = 2192) (p : Process)
    (he : 21 * e + 23 < 2^63) (hia : ia ≠ 0) (hib : ib ≠ 0) (hi : e + 2 ≤ i)
    (h : Desc e (ES11 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) p) (f2 : EmptyAt (e+2) p) (fi : EmptyAt i p) :
    let z := Process.next C6 p (.receive (req e 11) (.val [.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).1,.val (Spec.frames C6 (slice seed 1040 2144) (slice seed 2192 2208) 11 x3).2])) (envAt (23*e+11+1) [])
    (z.2 = some (.reply (some (word 11 ++ (Spec.cut (slice x3 0 1088)).ack))) ∧
      Desc e (ES12 cap e ia ib prior pend own m spent seed x0 x1 x2 x3 x4 x5) z.1) ∧ EmptyAt (e+2) z.1 ∧ EmptyAt i z.1 := by
  intro z
  have t1 : (21 * (e : Int) + 11).toNat = 21 * e + 11 := by omega
  have s1 : ¬ (9223372036854775797 ≤ 21 * e) := by omega
  have b1 : e ≤ 18446744073709551590 := by omega
  have n1 : i ≠ e := by omega
  have n2 : i ≠ e + 1 := by omega
  simp only [Desc,EmptyAt,ES0,ES1,ES2,ES3,ES4,ES5,ES6,ES7,ES8,ES9,ES10,ES11,ES12,boundG,opened,started,
      received,finished,publish,markOf,anc,bump,handleOf,Option.map_some,Option.getD_some] at h f2 fi ⊢
  obtain ⟨hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',hgaa',hgab',hha',hhb'⟩ := h
  obtain ⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩ := f2
  obtain ⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩ := fi
  host_sym [z,t1,s1,b1,n1,n2,hia,hib,ndN,hl,hp,hs,hc,ha,hb,haa,hab,hha,hhb,ha',hb',haa',hab',hga',hgb',
      hgaa',hgab',hha',hhb',len,aa,ab,ac,ad,ae,af,ag,ah,ai,aj,ba,bb,bc,bd,be,bf,bg,bh,bi,bj,l3,
      Process.next,Command.run,envAt,Dispatch.Fixture.env,List.map,World.lost,nd,
      Dispatch.Fixture.newDev,freshDevice,range8,range32,req,Spec.start,Spec.receive,Spec.finish,
      Spec.grant,Spec.cut,Spec.frames,Spec.take,Spec.ticket,Spec.receipt,Spec.closing,Spec.heir,
      Spec.pads,secret_six,receiptKey_six,receiptMasks_six,List.mergeSort,pieces,batchOf,batchAt,
      tick,xor_back,xor_back',xor_fore,xor_fore',slice_append_left,slice_append_right,slice_full,
      xor_zero16,ticket_six,tickText,tickText_length,slice_padded,range3,slice_cons,
      receipt_length,padded_length,_root_.bigEndian,_root_.mark,_root_.code]

end Retry.Renewal.Onward.Lifetime.Transition.Stream.Host.Fix
