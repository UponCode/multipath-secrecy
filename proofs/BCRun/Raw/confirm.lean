import BCRun.Raw.streamAnswer
import BCRun.Raw.live
import BCRun.Raw.parseFrame

set_option autoImplicit false

/-! `Endpoint.confirm`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def confirm_sc : Scope := ⟨[n!"self", n!"frame", n!"name", n!"echo", n!"material", n!"match"], [], [],
  Endpoint_confirm_around.imports⟩

/-- The name of a frame has four bytes. -/
theorem parseFrame_small {q : Prop} {b : Bytes} {k : Nat} {w w' : World} {u u' : Supply} {x : Nat × Bytes}
    (h : Runs q (Host.parseFrame b k) w u (.ok x) w' u') : x.1 < 4294967296 := by
  obtain ⟨p, c, h, _⟩ := h
  have h := h [] []
  unfold Host.parseFrame at h
  split at h
  · exact nomatch h
  · dsimp only at h
    split at h
    · exact nomatch h
    · injection h with h; injection h with h; subst h
      have h4 := number_lt (Host.slice b 0 4)
      have hl : (Host.slice b 0 4).length ≤ 4 := by
        unfold Host.slice
        simp only [List.length_take, List.length_drop]
        omega
      exact Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) hl)

/-- `ep.confirm(frame)`. -/
theorem raw_confirm (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (ht : s.txns.lookup a.db = none) (hl : q → a.loaded = 0)
    (hm : q → (w.handle r).mark + 1 < 9223372036854775808) (frame : Bytes) :
    Ends q s.txns (Host.Endpoint.confirm r frame) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ PostM 1 r a n s w s' w') (fun s' w' => PostM 1 r a n s w s' w')
      (call C (d + 4) .Endpoint_confirm none y [.obj (.ref a.obj), bytesV frame] [] s) := by
  refine of_tree Endpoint_confirm_same C (d+3) .Endpoint_confirm none rfl y _ _ s confirm_sc
    [n!"self", n!"frame"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have fs := f.store
  ev [Endpoint_confirm_src, Src.eval, Endpoint_confirm_body, h, eo, ec]
  simp only [Host.Endpoint.confirm, tr]
  splits
  · raises .raise, (by posts f)
  callee raw_live q C (d + 1) _ s w r a n h hq f e0 hl
  intro v s1 x w1 h1 q1 ⟨hv, p1⟩
  clear eo ec ep hp fs l1 l2 l3
  onward p1, e1 f1 fs1
  rw [← p1.grow.txns]
  go
  calleeRun raw_parseFrame q C (d + 2) _ s1 w1 h1 q1 frame 16
  rintro _ _ ⟨name, echo⟩ _ h2 q2 ⟨rfl, hs, hw⟩ hr
  have hb := parseFrame_small hr
  dsimp only at hb
  same hs hw
  go
  have hm1 : q → (w1.handle r).mark + 1 < 9223372036854775808 := fun y => by
    have := hm y; have := p1.mark; omega
  piece step_with (K := fun x fl _ _ _ => fl = .ret (boolV x)) h1 q1 f1 e1 (by rw [p1.grow.txns]; exact ht) hm1
    (by go) ?_
  · intro x s2 z st
    obtain ⟨h2, q2, f2, e2, hx⟩ := st.body f1 z
    clear st
    have eo := e2.obj
    go
    calleeL raw_streamAnswer q C d _ s2 w1 r a _ h2 q2 f2 e2 name echo (by omega)
    rintro _ s3 b w3 h3 q3 ⟨rfl, p3, ne⟩ _
    ev []
    exact Ends.returns h3 q3 (.pure _) ⟨⟨p3, fun _ hs => absurd hs ne⟩, rfl⟩
  · rintro x _ L s3 w3 h3 q3 ⟨p3, _, _, rfl, _, _⟩
    ev []
    exact Ends.returns h3 q3 (.pure _) ⟨rfl, PostM.next p1 e1 p3 (by omega)⟩

end BCRun
