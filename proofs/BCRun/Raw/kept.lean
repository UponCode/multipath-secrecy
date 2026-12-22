import BCRun.Lib3b

set_option autoImplicit false

/-! `Endpoint._kept`: the captured code object and the translated function. -/
namespace BCRun
open PyBC hiding cleanup
open PyBC.Gen
open Retry.Renewal.Onward.Lifetime.Transition.Stream.Host (Crypto Bytes World Ref)
open Retry.Renewal.Onward.Lifetime.Transition.Stream

def kept_sc : Scope := ⟨[n!"self"], [], [], Endpoint_kept_around.imports⟩

/-- `self._kept()`. It changes nothing. The translation has no attribute `loaded`; an undisturbed run has no data
key without a round (`hl`). -/
theorem raw_keptSame (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (_f : Files s.world w)
    (e : Ep s w r a n) (hl : q → a.loaded = 0) :
    Ends q s.txns (Host.Endpoint.kept r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ s' = s ∧ w' = w) (fun s' w' => s' = s ∧ w' = w)
      (call C (d + 1) .Endpoint_kept none y [.obj (.ref a.obj)] [] s) := by
  refine of_tree Endpoint_kept_same C d .Endpoint_kept none rfl y _ _ s kept_sc
    [n!"self"] false 0 rfl rfl (by rfl) rfl rfl rfl ?_
  have eo := e.obj
  have ec := e.conn
  ev [Endpoint_kept_src, Src.eval, Endpoint_kept_body, h, eo, ec]
  simp only [Host.Endpoint.kept, tr]
  splits
  · raises .raise, ⟨rfl, rfl⟩
  · raises .raise, ⟨rfl, rfl⟩
  · raises (.bind_raised (.refused fun z => ‹¬a.loaded = 0› (hl z))), ⟨rfl, rfl⟩
  · returns (.bind (.done rfl) (.pure _)), ⟨rfl, rfl, rfl⟩

/-- `self._kept()`, with `Post`. -/
theorem raw_kept (q : Prop) (C : Crypto) (d : Nat) (y : Yield) (s : St) (w : World) (r : Ref)
    (a : Adr) (n : Nat) (h : s.mode = .live) (hq : q → Quiet s.env) (f : Files s.world w)
    (e : Ep s w r a n) (hl : q → a.loaded = 0) :
    Ends q s.txns (Host.Endpoint.kept r) w (supply s.env)
      (fun _ v s' w' => v = noneV ∧ Post r a n s w s' w') (fun s' w' => Post r a n s w s' w')
      (call C (d + 1) .Endpoint_kept none y [.obj (.ref a.obj)] [] s) :=
  (raw_keptSame q C d y s w r a n h hq f e hl).imp (fun _ _ _ _ ⟨hv, hs, hw⟩ => by subst hs hw; exact ⟨hv, .refl f e⟩)
    (fun _ _ ⟨hs, hw⟩ => by subst hs hw; exact .refl f e)

end BCRun
