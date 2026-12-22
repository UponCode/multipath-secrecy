import BCRun.Block
import BCRun.Indoor
import BCRun.Raw.close
import BCRun.Answers

set_option autoImplicit false

/-! The block `with Core(*files) as x, ..:`. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto World Ref Part)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

/-- The `Core` in the cell `i` over the endpoint at `a` is open and has no open transaction. -/
structure Held (r : Ref) (i : Nat) (a : Adr) (s : St) (w : World) : Prop where
  co : Co s i a
  ep : ∃ n, Ep s w r a n
  idle : s.txns.lookup a.db = none

/-- What `Core.close` does at the end of the block. -/
structure Shut (r : Ref) (a : Adr) (s : St) (w : World) (s' : St) (w' : World) : Prop where
  st : ∃ n, s' = (s.setCell a.pend (.dict [])).setCell a.db (.conn (.store r) false n)
  handle : w' = {w with handle := Host.put w.handle r .blank}

variable {α : Type} {q : Prop} {C : Crypto} {run : Fn → Option Nat → Yield → List V → List V → St → Res St} {fn : Fn} {y : Yield} {k : Nat}
  {sc : Scope} {cur : Option V} {L : PyBC.Env Obj} {s : St} {w : World} {r : Ref} {cl x : PyBC.Expr} {rest : Items}
  {body : SM Obj St (Flow Obj)} {t : Ref → HM α} {B : Type}

/-- **A `with` block on a new `Core`.** The constructor may raise; otherwise the block runs with the open `Core`, and the
connection is closed on every way out of it. -/
theorem with_core (z : Yield)
    (O : St → World → Prop) (I : Adr → St → World → Prop)
    (hopen : Ends q s.txns (Host.Core.open r 0) w (supply s.env) (fun _ v s' w' => v = noneV ∧ ∃ a, Held r s.next a s' w' ∧ I a s' w') O
      (run .Core_open none z [.obj (.ref s.next), storeV r, anchorV r, nat 0] [] (s.alloc (.inst .Core []))))
    (hc : (evalE (prims C run fn y) k sc cl).val L cur s = some (match run .Core_open none z
        [.obj (.ref s.next), storeV r, anchorV r, nat 0] [] (s.alloc (.inst .Core [])) with
      | (.ok _, s1) => (.ok (.obj (.ref s.next)), s1)
      | r => r))
    (K : Adr → α → Flow Obj → PyBC.Env Obj → St → World → Prop) (E : Adr → PyBC.Env Obj → St → World → Prop)
    (hb : ∀ s1 w1 a, s1.mode = .live → (q → Quiet s1.env) → Held r s.next a s1 w1 → I a s1 w1 →
      Done (EndsL q s.txns (t r) w1 (supply s1.env) (fun o fl L' s2 w2 => Held r s.next a s2 w2 ∧ K a o fl L' s2 w2)
        (fun L' s2 w2 => Held r s.next a s2 w2 ∧ E a L' s2 w2))
        (thenS (asTarget (prims C run fn y) k sc x (.obj (.ref s.next)) cur L s1) fun _ L s =>
          evalWith (prims C run fn y) k sc rest body cur L s)) :
    Done (EndsL q s.txns (Host.withCore r t) w (supply s.env)
        (fun o fl L' s3 w3 => ∃ a s2 w2, K a o fl L' s2 w2 ∧ Shut r a s2 w2 s3 w3)
        (fun L' s3 w3 => (L' = L ∧ O s3 w3) ∨ ∃ a s2 w2, E a L' s2 w2 ∧ Shut r a s2 w2 s3 w3))
      (evalWith (prims C run fn y) k sc (.cons cl x rest) body cur L s) := by
  rw [with_item, hc]
  unfold Host.withCore
  rcases hr : run .Core_open none z [.obj (.ref s.next), storeV r, anchorV r, nat 0] [] (s.alloc (.inst .Core [])) with ⟨v | v, s1⟩
  · rw [hr] at hopen
    ev []
    rcases hopen with ⟨m1, q1, xv, w1, r1, e1⟩ | ⟨m1, w1, r1, e1⟩
    · exact .inl ⟨m1, q1, xv, w1, .bind_raised r1, .inl ⟨rfl, e1⟩⟩
    · exact .inr ⟨m1, w1, .bind_died r1, e1⟩
  rw [hr] at hopen
  obtain ⟨m1, q1, u, w1, r1, -, a, ⟨co, ⟨n1, ep⟩, idle⟩, i1⟩ := hopen
  have cell := co.cell
  ev [show s1.mode = .live from m1, enterV, cell]
  obtain ⟨⟨r2, L2, s2⟩, hbody, h2⟩ := hb s1 w1 a m1 q1 ⟨co, ⟨n1, ep⟩, idle⟩ i1
  rw [hbody]
  have shut : ∀ {w2 : World}, Held r s.next a s2 w2 → ∃ n s3, closeCoreV C (.obj (.ref s.next)) s2 = (.ok noneV, s3) ∧
      s3 = (s2.setCell a.pend (.dict [])).setCell a.db (.conn (.store r) false n) := by
    intro w2 ⟨co, ⟨n, ep⟩, idle⟩
    obtain ⟨eo, ec, ⟨kvs, ep, _⟩, e1, e2, e3, d1, d2, d3⟩ := ep
    exact ⟨n, _, close_core C _ _ a (epFields r (w2.handle r) a) r n kvs co.cell eo rfl rfl ep ec d3 idle, rfl⟩
  have finish : ∀ {w2 : World} {u2 : Supply}, Runs q (Host.closeHandle r) w2 u2 (.ok ()) {w2 with handle := Host.put w2.handle r .blank} u2 :=
    ⟨[], [], fun _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
  rcases r2 with v2 | fl
  · rcases h2 with ⟨m2, q2, xv, w2, hr2, hd, e2⟩ | ⟨m2, w2, hr2, f2⟩
    · obtain ⟨n, s3, hs, hs3⟩ := shut hd
      have e3 : s3.env = s2.env := by rw [hs3]; rfl
      have e4 : s3.mode = .live := by rw [hs3]; exact m2
      ev [show s2.mode = .live from m2, exitV, hs]
      refine .inl ⟨e4, by show q → Quiet s3.env; rw [e3]; exact q2, xv, {w2 with handle := Host.put w2.handle r .blank}, ?_, .inr ⟨a, s2, w2, e2, ⟨n, hs3⟩, rfl⟩⟩
      show Runs q _ w (supply s.env) .raised _ (supply s3.env)
      rw [e3]
      exact .bind r1 (.bind_raised (.cleanup_raised hr2 finish))
    · have nl : s2.mode ≠ .live := by rw [show s2.mode = .dead from m2]; exact fun x => nomatch x
      ev [gate_stopped _ _ nl]
      exact .inr ⟨m2, w2, .bind r1 (.bind_died (.cleanup_died hr2)), f2⟩
  · obtain ⟨m2, q2, o, w2, hr2, hd, k2⟩ := h2
    obtain ⟨n, s3, hs, hs3⟩ := shut hd
    have e3 : s3.env = s2.env := by rw [hs3]; rfl
    have e4 : s3.mode = .live := by rw [hs3]; exact m2
    ev [show s2.mode = .live from m2, exitV, hs]
    refine ⟨e4, by show q → Quiet s3.env; rw [e3]; exact q2, o, {w2 with handle := Host.put w2.handle r .blank}, ?_, a, s2, w2, k2, ⟨n, hs3⟩, rfl⟩
    show Runs q _ w (supply s.env) (.ok o) _ (supply s3.env)
    rw [e3]
    exact .bind r1 (.bind (.cleanup_ok hr2) (.bind finish (.pure _)))
end BCRun
