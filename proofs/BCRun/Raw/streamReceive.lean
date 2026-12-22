import BCRun.Frame
import BCRun.Raw.grant
import BCRun.Raw.takeMask
import BCRun.Raw.fromRaw
import BCRun.Raw.wireId

set_option autoImplicit false

/-! `Endpoint._stream_receive`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def streamReceive_sc : Scope := ⟨[n!"self", n!"name", n!"routes", n!"claimed_tag", n!"floor", n!"left", n!"action",
  n!"row", n!"raw", n!"valid", n!"material", n!"ack"], [], [], Endpoint_streamReceive_around.imports⟩

/-- A parsed frame: the name and the payload. -/
@[bc] def framePair (x : Nat × Bytes) : V := .tup [nat x.1, bytesV x.2]

/-- `self._stream_receive(name, routes, claimed_tag)` with the list of the two parsed frames in the cell `i`. It runs
inside a step, so an exception may leave different stores (`Fell`). The count of checks grows. -/
theorem raw_streamReceive (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat) (p0 p1 : Nat × Bytes) (tag : Bytes) (i : Nat) (hi : i < s.next) (hio : i ∉ a.own)
    (hc : s.cell i = some (.list [framePair p0, framePair p1])) (hb : name < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.streamReceive C r name [p0, p1] tag) w (supply s.env)
      (fun x v s' w' => v = optB x ∧ Post r a n s w s' w' ∧ CheckUp r s.world s'.world)
      (fun s' w' => Fell r a n s w s' w')
      (call C (d + 3) .Endpoint_streamReceive none y [.obj (.ref a.obj), nat name, .obj (.ref i), bytesV tag] [] s) := by
  refine of_tree Endpoint_streamReceive_same C (d+2) .Endpoint_streamReceive none rfl y _ _ s streamReceive_sc
    [n!"self", n!"name", n!"routes", n!"claimed_tag"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  simp only [Adr.own, List.mem_cons, List.not_mem_nil, or_false, not_or] at hio
  obtain ⟨i1, i2, i3⟩ := hio
  have := n1.symm
  have := n2.symm
  have := n3.symm
  have fs := f.store
  ev [Endpoint_streamReceive_src, Src.eval, Endpoint_streamReceive_body, h, eo, ec]
  simp only [Host.Endpoint.streamReceive, Host.Sql.mask, Host.Endpoint.verify, Host.Endpoint.roundTag, Host.xorB, tr]
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by posts f)
  tr1 [fs, hw]
  go
  op e2
  tr1 [fs, hw]
  by_cases hl : x.dev.checks < x.dev.checkCap
  rotate_left
  · rw [rule_receive_off hl]
    have ao := receive_off hl
    go
    raises .raise, (by posts f)
  rw [rule_receive_first hl]
  have aa := receive_on hl x.dev.floor name
  have ra := rule_receive_on hl x.dev.floor name
  have a1 := receive_first hl x.dev.floor name
  by_cases hf : name ≤ x.dev.floor
  · go
    op e3
    tr1 [fs, hw]
    go
    returns (.pure _), ⟨rfl, by posts f.putStore, .mk hw fun x1 h1 => ?_⟩
    ev [] at h1
    injection h1 with h1
    rw [← h1]; exact Nat.lt_succ_self _
  go
  op e3
  tr1 [fs, hw]
  go
  here s2 hs
  there w2 hw2
  obtain ⟨x2, k2, ha, hm⟩ : ∃ x2, Stop q (supply s.env) 0 r a n s w s2 w2 (n + 1) x2 ∧ x.dev.checks < x2.dev.checks ∧
      s2.cell i = some (.list [framePair p0, framePair p1]) := by
    subst hs hw2
    exact ⟨{x with dev := {x.dev with checks := x.dev.checks + 1}},
      ⟨h, by assumption, by left, by posts f.putStore, by val [], by val []⟩, Nat.lt_succ_self _, by go⟩
  clear hs hw2 eo ec ep hp e0 l1 l2 l3 hc
  resume k2
  have hi2 : i < s2.next := Nat.lt_of_lt_of_le hi p2.grow.next
  try go
  op e4
  tr1 [fs2, hw2]
  have up : ∀ x1 : Host.Store, s2.world.store r = some x1 → x.dev.checks < x1.dev.checks := fun x1 h1 => by
    rw [hw2] at h1; injection h1 with h1; rw [← h1]; exact ha
  rcases hg : Host.dictGet x2.dev.masks name with _ | pad
  · go
    by_cases hx : p0.2.length = p1.2.length
    · go
      returns (.bind (.pure _) (.pure _)), ⟨rfl, by posts f2, .mk hw up⟩
    · go
      raises .raise, (by posts f2)
  go
  by_cases hx : p0.2.length = p1.2.length
  rotate_left
  · go
    raises .raise, (by posts f2)
  go
  simp only [tr]
  by_cases hd : pad.length = 16
  rotate_left
  · go
    raises .raise, (by posts f2)
  by_cases hr : (Host.xorBytes p0.2 p1.2).length = 1088
  rotate_left
  · go
    raises .raise, (by posts f2)
  by_cases ht : C.roundTag (w2.handle r).roundKey pad (Host.xorBytes p0.2 p1.2) = tag
  rotate_left
  · go
    here s3 hs
    have k3 : Rest q (supply s.env) 0 r a n s w s3 w2 := by subst hs; exact ⟨m2, by assumption, by left, by posts f2⟩
    have g3 : s3.world = s2.world := by subst hs; rfl
    clear hs
    leave
    proceed k3
    calleeRun raw_takeMask q C (d + 1) _ _ _ r a _ m2 q2 f2 e2 name hb
    rintro _ s4 x4 w4 h4 q4 ⟨rfl, p4⟩ hr
    go
    exact Ends.returns h4 q4 (.pure _) ⟨rfl, PostM.next p2 e2 p4 (by omega), .mk hw fun x1 h1 =>
      (frame_takeMask name).checks hr (by rw [fs2, g3]; exact up) x1 (by rw [p4.files.store]; exact h1)⟩
  go
  here s3 hs
  have k3 : Rest q (supply s.env) 0 r a n s w s3 w2 := by subst hs; exact ⟨m2, by assumption, by left, by posts f2⟩
  have g3 : s3.world = s2.world := by subst hs; rfl
  clear hs
  leave
  proceed k3
  calleeRun raw_takeMask q C (d + 1) _ _ _ r a _ m2 q2 f2 e2 name hb
  rintro _ s4 x4 w4 h4 q4 ⟨rfl, p4⟩ hr
  have up4 := (frame_takeMask name).checks hr (by rw [fs2, g3]; exact up)
  have k4 : Rest q (supply s4.env) 0 r a n s w s4 w4 := .call p2 e2 h4 q4 rfl p4 (Nat.le_refl _)
  clear p4 hr h4 q4 up g3
  depart
  proceed k4
  go
  callee raw_fromRaw q C (d + 1) _ _ w4 m2 q2 (Host.xorBytes p0.2 p1.2) 1024 16
  rintro _ s5 m w5 h5 q5 ⟨rfl, hs, hw'⟩
  same hs hw'
  go
  calleeRun raw_grant q C d _ _ _ r a _ m2 q2 f2 e2 name m
  rintro _ s5 x5 w5 h5 q5 ⟨rfl, p5⟩ hr
  have up5 := (frame_grant name m).checks hr up4
  have k5 : Rest q (supply s5.env) 0 r a n s w s5 w5 := .call p2 e2 h5 q5 rfl p5 (Nat.le_refl _)
  clear p5 hr h5 q5 up4
  depart
  proceed k5
  go
  op e6
  rcases hw2 : s5.world.store r with _ | x3
  · go
    raises (.bind_raised (.fails (by val [fs2, hw2]))), (by posts f2)
  tr1 [fs2, hw2]
  go
  have lt3 := up5 x3 (by rw [fs2]; exact hw2)
  here s6 hs
  there w6 hw6
  obtain ⟨x4, k6, h4⟩ : ∃ x4, Stop q (supply s5.env) 0 r a n s w s6 w6 (n2 + 1) x4 ∧ x.dev.checks < x4.dev.checks := by
    subst hs hw6
    exact ⟨{x3 with dev := {x3.dev with floor := name}},
      ⟨m2, by assumption, by left, by posts f2.putStore, by val [], by val []⟩, lt3⟩
  clear hs hw6 hw2 up5 lt3
  depart
  resume k6
  callee raw_wireId q C (d + 1) _ _ w6 m2 q2 name
  rintro _ s7 wire w7 h7 q7 ⟨rfl, hs, hw'⟩
  same hs hw'
  go
  have done : ∀ s' : St, s'.world.store r = some x4 → CheckUp r s.world s'.world := fun s' h' =>
    .mk hw fun x1 h1 => by rw [h'] at h1; injection h1 with h1; rw [← h1]; exact h4
  by_cases hn : name < 12
  rotate_left
  · go
    returns (.pure _), ⟨rfl, p2, done s6 hw2⟩
  go
  op e7
  rcases hk : insertKey x4.dev.recovery name (wire ++ m.ack, ([] : Bytes)) with _ | t
  · go
    raises (.bind_raised (.fails (by val [fs2, hw2, insertRow_eq, hk]))), (by posts f2)
  go
  returns (.bind (.done (by val [fs2, hw2, insertRow_eq, hk])) (.pure _)), ⟨rfl, by posts f2.putStore, ?_⟩
  refine .mk hw fun x1 h1 => ?_
  ev [] at h1
  injection h1 with h1
  rw [← h1]; exact h4

end BCRun
