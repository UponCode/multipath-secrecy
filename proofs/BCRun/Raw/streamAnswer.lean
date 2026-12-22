import BCRun.Frame
import BCRun.Raw.grant

set_option autoImplicit false

/-! `Endpoint._stream_answer`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def streamAnswer_sc : Scope := ⟨[n!"self", n!"name", n!"echo", n!"left", n!"material", n!"match", n!"action", n!"cur"],
  [], [], Endpoint_streamAnswer_around.imports⟩

set_option hygiene false in
/-- The end of a right answer: the attempt is closed and the material is granted. `k` is the last stop, `z` its store,
`c` its change count, `b` says that the count of answers has grown. -/
local macro "answered" k:ident z:ident c:term:max b:ident : tactic => `(tactic| (
  resume $k
  try go
  op e4
  by_cases ho : (Host.Store.dev $z).outstanding = name
  · tr1 [fs2, hw2, ho]
    go
    here s4 hs
    there w4 hw4
    obtain ⟨x4, k4, hc⟩ : ∃ x4, Stop q (supply s.env) 0 r a n s w s4 w4 ($c + 1) x4 ∧ x.dev.answers < x4.dev.answers := by
      subst hs hw4
      exact ⟨{$z with dev := {Host.Store.dev $z with outstanding := 0}},
        ⟨m2, by assumption, by left, by posts f2.putStore, by val [], by val [ho]⟩, $b⟩
    clear hs hw4
    leave
    resume k4
    simp only [Host.need, tr]
    calleeRun raw_grant q C d _ _ _ r a _ m2 q2 f2 e2 name m
    rintro v s5 ⟨⟩ w5 h5 q5 ⟨rfl, p5⟩ hr
    ev []
    refine Ends.returns h5 q5 (.pure _) ⟨rfl, PostM.next p2 e2 p5 (Nat.le_refl _), fun hx => ?_⟩
    obtain ⟨x5, h5, ha5, _⟩ := (frame_grant name m).run hr x (by rw [p5.files.store]; exact hx)
    rw [fs2, hw2] at h5
    injection h5 with h5
    subst h5
    omega
  · tr1 [fs2, hw2, ho]
    go
    raises .raise, (by posts (f2.putSame hw2))))

/-- `self._stream_answer(name, echo)`. It runs inside a step, so an exception may leave different stores (`Fell`). The
count of answers grows, so the store is another one than before. A larger name does not fit into the SQL statement; the
name comes from four bytes of a frame. -/
theorem raw_streamAnswer (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (name : Nat) (echo : Bytes)
    (hb : name < 9223372036854775808) :
    Ends q s.txns (Host.Endpoint.streamAnswer r name echo) w (supply s.env)
      (fun x v s' w' => v = boolV x ∧ Post r a n s w s' w' ∧ s'.world.store r ≠ s.world.store r)
      (fun s' w' => Fell r a n s w s' w')
      (call C (d + 3) .Endpoint_streamAnswer none y [.obj (.ref a.obj), nat name, bytesV echo] [] s) := by
  refine of_tree Endpoint_streamAnswer_same C (d+2) .Endpoint_streamAnswer none rfl y _ _ s streamAnswer_sc
    [n!"self", n!"name", n!"echo"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have e0 := e
  obtain ⟨eo, ec, ⟨kvs, ep, hp⟩, l1, l2, l3, n1, n2, n3⟩ := e
  have := n1.symm
  have := n2.symm
  have := n3.symm
  have fs := f.store
  ev [Endpoint_streamAnswer_src, Src.eval, Endpoint_streamAnswer_body, h, eo, ec]
  simp only [Host.Endpoint.streamAnswer, tr]
  op e1
  rcases hw : s.world.store r with _ | x
  · go
    raises (.bind_raised (.fails (by val [fs, hw]))), (by posts f)
  tr1 [fs, hw]
  go
  by_cases hc : x.dev.answers < x.dev.answerCap
  rotate_left
  · rw [rule_answer_off hc]
    ev [h, answer_off hc]
    raises .raise, (by posts f)
  rw [rule_answer_first hc]
  ev [h, answer_first hc]
  go
  op e2
  tr1 [fs, hw]
  go
  have aa := answer_on hc
  have ra := rule_answer_on hc
  rcases hg : Host.dictGet (w.handle r).pending name with _ | m
  · -- nobody waits for this answer
    have hf : dictFind (.lit (.int name)) kvs = some none := (hp.find name).trans (by rw [hg]; rfl)
    go
    returns (.pure _), ⟨rfl, by posts f.putStore, by ev [hw]; exact some_ne (·.dev.answers) (Nat.succ_ne_self _)⟩
  · have hf : dictFind (.lit (.int name)) kvs = some (some (materialV m)) := (hp.find name).trans (by rw [hg]; rfl)
    go
    by_cases hm : echo = m.ack
    · go
      here s2 hs
      there w2 hw2
      obtain ⟨n2, x2, k2, ha⟩ : ∃ n2 x2, Stop q (supply s.env) 0 r a n s w s2 w2 n2 x2 ∧ x.dev.answers < x2.dev.answers := by
        subst hs hw2
        refine ⟨n + 1, {x with dev := {x.dev with answers := x.dev.answers + 1}},
          ⟨h, by assumption, by left, ?_, by go, by val []⟩, Nat.lt_succ_self _⟩
        marks e0, n + 1, (f.putStore.withHandle _), (hp.pop name)
      clear hs hw2 eo ec ep hp e0 l1 l2 l3
      by_cases hn : name < 12
      · resume k2
        go
        op e3
        tr1 [fs2, hw2]
        go
        here s3 hs
        there w3 hw3
        obtain ⟨x3, k3, hc3⟩ : ∃ x3, Stop q (supply s.env) 0 r a n s w s3 w3 (n2 + hits x2.dev.recovery name) x3 ∧ x.dev.answers < x3.dev.answers := by
          subst hs hw3
          refine ⟨{x2 with dev := {x2.dev with recovery := Host.dictPop x2.dev.recovery name}},
            ⟨m2, by assumption, by left, ?_, by val [], by val []⟩, ha⟩
          rcases Nat.eq_zero_or_pos (hits x2.dev.recovery name) with hz | hz
          · have := hits_zero hz
            posts f2.putStore
          · posts f2.putStore
        clear hs hw3
        leave
        answered k3 x3 (n2 + hits x2.dev.recovery name) hc3
      · answered k2 x2 n2 ha
    · go
      here s2 hs
      there w2 hw2
      obtain ⟨n2, x2, k2, ha⟩ : ∃ n2 x2, Stop q (supply s.env) 0 r a n s w s2 w2 n2 x2 ∧ x.dev.answers < x2.dev.answers := by
        subst hs hw2
        refine ⟨n + 1, {x with dev := {x.dev with answers := x.dev.answers + 1}},
          ⟨h, by assumption, by left, ?_, by go, by val []⟩, Nat.lt_succ_self _⟩
        marks e0, n + 1, (f.putStore.withHandle _), (hp.pop name)
      clear hs hw2 eo ec ep hp e0 l1 l2 l3
      resume k2
      by_cases hn : name < 12
      · go
        op e3
        tr1 [fs2, hw2]
        go
        returns (.pure _), ⟨rfl, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos (hits x2.dev.recovery name) with hz | hz
          · have := hits_zero hz
            posts f2.putStore
          · posts f2.putStore
        · ev []
          exact some_ne (·.dev.answers) (Nat.ne_of_gt ha)
      · go
        returns (.pure _), ⟨rfl, p2, ?_⟩
        rw [hw2]
        exact some_ne (·.dev.answers) (Nat.ne_of_gt ha)

end BCRun
