import BCRun.CoreObj

set_option autoImplicit false

/-! `Core._side`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref Role)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def side_sc : Scope := ⟨[n!"self", n!"role"], [], [], Core_side_around.imports⟩

/-- `self._side(role)` gives the endpoint of the `Core`. -/
theorem raw_side (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n c : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (_f : Files s.world w)
    (e : Ep s w r a n) (o : Co s c a) (p : Role) :
    Ends q s.txns (Host.Core.side r p) w (supply s.env)
      (fun x v s' w' => (v = .obj (.ref a.obj) ∧ x = r ∧ (w.handle r).role = p) ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .Core_side none y [.obj (.ref c), roleV p] [] s) := by
  refine of_tree Core_side_same C d .Core_side none rfl y _ _ s side_sc
    [n!"self", n!"role"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  have oc := o.cell
  ev [Core_side_src, Src.eval, Core_side_body, h, eo, ec, oc]
  simp only [Host.Core.side, tr]
  splits
  · raises .raise, ⟨rfl, rfl⟩
  · returns (.pure _), ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end BCRun
