import BCRun.CoreObj
import BCRun.Raw.side
import BCRun.Raw.live

set_option autoImplicit false

/-! `Core._stream`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def stream_sc : Scope := ⟨[n!"self", n!"role", n!"ep"], [], [], Core_stream_around.imports⟩

/-- `self._stream(role)` gives the endpoint of the `Core` if it is open. It changes nothing. -/
theorem raw_stream (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (p : Role) (hl : q → a.loaded = 0) :
    Ends q s.txns (Host.Core.stream r p) w (supply s.env)
      (fun x v s' w' => (v = .obj (.ref a.obj) ∧ x = r ∧ (w.handle r).role = p) ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 3) .Core_stream none y [.obj (.ref c), roleV p] [] s) := by
  refine of_tree Core_stream_same C (d + 2) .Core_stream none rfl y _ _ s stream_sc
    [n!"self", n!"role"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  have oc := o.cell
  ev [Core_stream_src, Src.eval, Core_stream_body, h, eo, ec, oc]
  simp only [Host.Core.stream, tr]
  callee raw_side q C (d + 1) _ s w r a n c h hq f e o p
  intro v s1 x w1 h1 q1 ⟨⟨hv, hx, hp1⟩, hs, hw⟩
  same hs hw
  subst v x
  go
  callee raw_liveSame q C d _ s w r a n h hq f e hl
  intro v s1 _ w1 h1 q1 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  go
  returns (.pure _), ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end BCRun
