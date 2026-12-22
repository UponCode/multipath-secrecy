import BCRun.Raw.kept

set_option autoImplicit false

/-! `Endpoint._live`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def live_sc : Scope := ⟨[n!"self"], [], [], Endpoint_live_around.imports⟩

/-- `self._live()`. It changes nothing. -/
theorem raw_liveSame (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (hl : q → a.loaded = 0) :
    Ends q s.txns (Host.Endpoint.live r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 2) .Endpoint_live none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_live_same C (d + 1) .Endpoint_live none rfl y _ _ s live_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  ev [Endpoint_live_src, Src.eval, Endpoint_live_body, h, eo, ec]
  simp only [Host.Endpoint.live, tr]
  callee raw_keptSame q C d _ s w r a n h hq f e hl
  intro v s1 _ w1 h1 q1 ⟨hv, hs, hw⟩
  same hs hw
  subst v
  splits
  · raises .raise, ⟨rfl, rfl⟩
  · returns (.pure _), ⟨rfl, rfl, rfl⟩

/-- `self._live()`, with `Post`. -/
theorem raw_live (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (hl : q → a.loaded = 0) :
    Ends q s.txns (Host.Endpoint.live r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 2) .Endpoint_live none y [.obj (.ref a.obj)] [] s) :=
  (raw_liveSame q C d y s w r a n h hq f e hl).imp (fun _ _ _ _ ⟨hv, hs, hw⟩ => by subst hs hw; exact ⟨hv, .refl f e⟩)
    (fun _ _ ⟨hs, hw⟩ => by subst hs hw; exact .refl f e)

end BCRun
